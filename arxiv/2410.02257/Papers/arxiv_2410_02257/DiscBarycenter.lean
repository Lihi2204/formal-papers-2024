module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir Jaćimović and David Kalaj, "Conformal and holomorphic barycenters in hyperbolic balls",
arXiv:2410.02257, https://arxiv.org/abs/2410.02257. Original paper copyright (c) 2024
Vladimir Jaćimović and David Kalaj, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2410_02257.BergmanBarycenter
public import Papers.arxiv_2410_02257.PoincareBarycenter
public import Papers.arxiv_2410_02257.DiscExamples

/-!
# Planar Unit-Disc Conformal Barycenters (Section 1) and Section 6 Barycenter Completions

This module formalizes the planar unit-disc introduction results of Section 1 (`\ref{Intro}`,
Theorems 1.1 `\ref{disc2}`, 1.3, 1.4, 1.6, and 1.7 `\ref{Conf_invar}`, and Definitions 1.2 and
1.5) and connects the concrete planar examples of Section 6 (`DiscExamples.lean`) directly to the
conformal barycenter and potential-minimization theorems of Vladimir Jaćimović and David Kalaj,
*"Conformal and holomorphic barycenters in hyperbolic balls"* (`arXiv:2410.02257`), proved under
standard Lean axioms:

* Identification of `poincareReflection` with `discReflection` on the open unit disc
  (`poincareReflection_complex_eq_discReflection`).
* **Theorem 1.1** (`\ref{disc2}`) and **Definition 1.2** (`theorem_1_1_disc_conformalBarycenter`,
  `theorem_1_1_disc_conformalBarycenter_angle`): existence and uniqueness of the conformal
  barycenter `c = conformalBarycenter ℂ D` of any `poincareMeasure`-null-measurable subset
  `D ⊆ ball (0 : ℂ) 1` with `0 < poincareMeasure ℂ D < ⊤`, with `c` independent of the rotation
  angle `θ : ℝ` and without boundary logarithmic moment integrability assumptions.
* **Theorem 1.3** (`theorem_1_3_disc_potential_min`,
  `theorem_1_3_disc_renormalized_potential_min`,
  `theorem_1_3_disc_potential_diverges_without_log_integrability`): unique global minimization of
  the renormalized planar hyperbolic potential `renormalizedBergmanPotential (poincareMeasure ℂ) A`
  at `conformalBarycenter ℂ A` for every `poincareMeasure`-null-measurable `A ⊆ ball (0 : ℂ) 1`
  with `0 < poincareMeasure ℂ A < ⊤`, minimization of the unrenormalized potential
  `bergmanPotential (poincareMeasure ℂ) A` (`\ref{potential_disc1}`) under sharp boundary
  logarithmic integrability, and divergence of the unrenormalized potential on
  `rapidBoundaryAnnuli`.
* **Theorem 1.4** and **Definition 1.5** (`theorem_1_4_disc_finite_conformalBarycenter`,
  `theorem_1_4_disc_finite_conformalBarycenter_angle`), and **Theorem 1.6**
  (`theorem_1_6_disc_finite_potential_min`): existence and uniqueness up to rotation of a centering
  Möbius map for finite point tuples in `ball (0 : ℂ) 1`, together with unique minimization of
  `finiteBergmanPotential`.
* **Theorem 1.7** (`\ref{Conf_invar}`, `theorem_1_7_disc_conformal_invariance`): conformal
  invariance of `conformalBarycenter ℂ` under orientation-preserving Möbius transformations
  `discMoebius θ a` without boundary logarithmic integrability assumptions.
* **Section 6 Barycenter & Minimizer Completions**:
  - First example (ellipse and egg-shaped domain): `conformalBarycenter_ellipseDomain`,
    `poincareMeasureBarycenter_volume_ellipseDomain`, `conformalBarycenter_eggDomain`,
    `poincareMeasureBarycenter_volume_eggDomain_ne_half`, and
    `poincareMeasureBarycenter_volume_not_conformal_invariant`.
  - Second example (two-point disc barycenter and potential minimizer):
    `finiteConformalBarycenter_twoPoint_eq_twoPointCritIn`,
    `finiteConformalBarycenter_twoPoint_eq_zero`, and
    `isMinOn_twoPointDiscPotential_twoPointCritIn`.
  - Third example (three-point closed-form barycenter and potential minimizer):
    `finiteConformalBarycenter_threePointExample` and
    `isMinOn_threePointDiscPotential_threePointExampleBarycenter`.

## Main declarations

* `Papers.arxiv_2410_02257.poincareReflection_complex_eq_discReflection`: identification of
  `poincareReflection` and `discReflection` on `ball (0 : ℂ) 1`.
* `Papers.arxiv_2410_02257.theorem_1_1_disc_conformalBarycenter`,
  `Papers.arxiv_2410_02257.theorem_1_1_disc_conformalBarycenter_angle`: Theorem 1.1
  (`\ref{disc2}`).
* `Papers.arxiv_2410_02257.theorem_1_3_disc_potential_min`,
  `Papers.arxiv_2410_02257.theorem_1_3_disc_renormalized_potential_min`,
  `Papers.arxiv_2410_02257.theorem_1_3_disc_potential_diverges_without_log_integrability`:
  Theorem 1.3 (`\ref{potential_disc1}`).
* `Papers.arxiv_2410_02257.theorem_1_4_disc_finite_conformalBarycenter`,
  `Papers.arxiv_2410_02257.theorem_1_4_disc_finite_conformalBarycenter_angle`: Theorem 1.4.
* `Papers.arxiv_2410_02257.theorem_1_6_disc_finite_potential_min`: Theorem 1.6.
* `Papers.arxiv_2410_02257.theorem_1_7_disc_conformal_invariance`: Theorem 1.7
  (`\ref{Conf_invar}`).
* `Papers.arxiv_2410_02257.conformalBarycenter_ellipseDomain`,
  `Papers.arxiv_2410_02257.poincareMeasureBarycenter_volume_ellipseDomain`,
  `Papers.arxiv_2410_02257.conformalBarycenter_eggDomain`,
  `Papers.arxiv_2410_02257.poincareMeasureBarycenter_volume_eggDomain_ne_half`,
  `Papers.arxiv_2410_02257.poincareMeasureBarycenter_volume_not_conformal_invariant`:
  Section 6 first example barycenter completions.
* `Papers.arxiv_2410_02257.finiteConformalBarycenter_twoPoint_eq_twoPointCritIn`,
  `Papers.arxiv_2410_02257.finiteConformalBarycenter_twoPoint_eq_zero`,
  `Papers.arxiv_2410_02257.isMinOn_twoPointDiscPotential_twoPointCritIn`:
  Section 6 second example barycenter and minimizer completions.
* `Papers.arxiv_2410_02257.finiteConformalBarycenter_threePointExample`,
  `Papers.arxiv_2410_02257.isMinOn_threePointDiscPotential_threePointExampleBarycenter`:
  Section 6 third example barycenter and minimizer completions.

## Source correspondence

* `\ref{disc2}` (Section 1, Theorem 1.1 & Definition 1.2):
  `theorem_1_1_disc_conformalBarycenter`, `theorem_1_1_disc_conformalBarycenter_angle`.
* `\ref{potential_disc1}` (Section 1, Theorem 1.3): `theorem_1_3_disc_potential_min`,
  `theorem_1_3_disc_renormalized_potential_min`,
  `theorem_1_3_disc_potential_diverges_without_log_integrability`.
* Section 1, Theorem 1.4 & Definition 1.5: `theorem_1_4_disc_finite_conformalBarycenter`,
  `theorem_1_4_disc_finite_conformalBarycenter_angle`.
* Section 1, Theorem 1.6: `theorem_1_6_disc_finite_potential_min`.
* `\ref{Conf_invar}` (Section 1, Theorem 1.7): `theorem_1_7_disc_conformal_invariance`.
* Section 6, Examples 6.1–6.3: `conformalBarycenter_ellipseDomain`,
  `poincareMeasureBarycenter_volume_ellipseDomain`, `conformalBarycenter_eggDomain`,
  `poincareMeasureBarycenter_volume_eggDomain_ne_half`,
  `poincareMeasureBarycenter_volume_not_conformal_invariant`,
  `finiteConformalBarycenter_twoPoint_eq_twoPointCritIn`,
  `finiteConformalBarycenter_twoPoint_eq_zero`,
  `isMinOn_twoPointDiscPotential_twoPointCritIn`,
  `finiteConformalBarycenter_threePointExample`,
  `isMinOn_threePointDiscPotential_threePointExampleBarycenter`.
-/

public section

namespace Papers.arxiv_2410_02257

open MeasureTheory Metric Set
open scoped InnerProductSpace

section PlanarIntroduction

/-- On the open unit disc of `ℂ`, `poincareReflection a z` coincides with `discReflection a z`. -/
theorem poincareReflection_complex_eq_discReflection {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    poincareReflection a z = discReflection a z := by
  have hden_eq : (poincareDenom z a : ℂ) =
      (1 - starRingEnd ℂ a * z) * (1 - a * starRingEnd ℂ z) := by
    apply Complex.ext <;>
      simp only [poincareDenom_def, Complex.normSq_apply, ← Complex.normSq_eq_norm_sq,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im,
        Complex.ofReal_re, Complex.ofReal_im] <;> ring
  have hd : 1 - starRingEnd ℂ a * z ≠ 0 := by
    intro h0
    have h1 : starRingEnd ℂ a * z = 1 := (sub_eq_zero.mp h0).symm
    have hlt : ‖starRingEnd ℂ a * z‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg a, norm_nonneg z]
    rw [h1, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hden_ne : (poincareDenom z a : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (poincareDenom_pos hz ha).ne'
  rw [poincareReflection_def, discReflection_def]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_sub, Complex.ofReal_one]
  rw [inv_mul_eq_div, div_eq_div_iff hden_ne hd, hden_eq]
  simp only [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
  apply Complex.ext <;>
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring

private lemma ballAutomorphism_complex_eq_discReflection (a z : ℂ) :
    Complex.ballAutomorphism a z = discReflection a z := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [Complex.ballAutomorphism_def, Complex.ballProjCLM_zero, discReflection_zero_left]
    simp
  · have hproj : Complex.ballProjCLM a z = z := by
      rw [Complex.ballProjCLM_apply]
      have ha_sq : ((‖a‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ a * a := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      have hconj_ne : starRingEnd ℂ a ≠ 0 := mt (map_eq_zero (starRingEnd ℂ)).mp ha0
      simp only [smul_eq_mul, RCLike.inner_apply, ha_sq]
      field_simp [ha0, hconj_ne]
    rw [Complex.ballAutomorphism_def, hproj, sub_self, smul_zero, sub_zero, discReflection_def,
      smul_eq_mul, RCLike.inner_apply, inv_mul_eq_div, mul_comm z (starRingEnd ℂ a)]

private lemma ballAutomorphism_complex_eq_poincareReflection {a z : ℂ}
    (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    Complex.ballAutomorphism a z = poincareReflection a z :=
  (ballAutomorphism_complex_eq_discReflection a z).trans
    (poincareReflection_complex_eq_discReflection ha hz).symm

private lemma poincareMeasure_complex_eq_bergmanMeasure_aux :
    poincareMeasure ℂ = bergmanMeasure ℂ := by
  rw [poincareMeasure_def, bergmanMeasure_def]
  simp [Complex.finrank_real_complex]

private lemma conformalBarycenter_complex_eq_bergmanMeasureBarycenter
    {A : Set ℂ} (hA_meas : NullMeasurableSet A (poincareMeasure ℂ))
    (hA_sub : A ⊆ ball (0 : ℂ) 1)
    (hA_pos : 0 < poincareMeasure ℂ A) (hA_fin : poincareMeasure ℂ A < ⊤) :
    conformalBarycenter ℂ A = bergmanMeasureBarycenter (poincareMeasure ℂ) A := by
  have hc_mem : conformalBarycenter ℂ A ∈ ball (0 : ℂ) 1 :=
    conformalBarycenter_mem_ball hA_meas hA_sub hA_pos hA_fin
  have hint_p : ∫ z in A, poincareReflection (conformalBarycenter ℂ A) z ∂poincareMeasure ℂ = 0 :=
    integral_poincareReflection_conformalBarycenter hA_meas hA_sub hA_pos hA_fin
  have hint_b : ∫ z in A, Complex.ballAutomorphism (conformalBarycenter ℂ A) z
      ∂poincareMeasure ℂ = 0 := by
    have hcongr : ∀ᵐ z ∂poincareMeasure ℂ, z ∈ A →
        Complex.ballAutomorphism (conformalBarycenter ℂ A) z =
          poincareReflection (conformalBarycenter ℂ A) z :=
      Filter.Eventually.of_forall fun z hzA ↦
        ballAutomorphism_complex_eq_poincareReflection
          (mem_ball_zero_iff.mp hc_mem) (mem_ball_zero_iff.mp (hA_sub hzA))
    rw [setIntegral_congr_ae₀ hA_meas hcongr, hint_p]
  exact eq_bergmanMeasureBarycenter_of_integral_eq_zero hA_meas hA_sub hA_pos hA_fin hc_mem hint_b

private lemma finiteConformalBarycenter_complex_eq_finiteHolomorphicBarycenter_aux
    {ι : Type*} [Fintype ι] [Nonempty ι] {ζ : ι → ℂ} (hζ : ∀ k, ζ k ∈ ball (0 : ℂ) 1) :
    finiteConformalBarycenter ζ = finiteHolomorphicBarycenter ζ := by
  have hc_mem : finiteConformalBarycenter ζ ∈ ball (0 : ℂ) 1 :=
    finiteConformalBarycenter_mem_ball (existsUnique_sum_poincareReflection_eq_zero hζ)
  have hsum_p : ∑ k : ι, poincareReflection (finiteConformalBarycenter ζ) (ζ k) = 0 :=
    sum_poincareReflection_finiteConformalBarycenter hζ
  have hsum_b : ∑ k : ι, Complex.ballAutomorphism (finiteConformalBarycenter ζ) (ζ k) = 0 := by
    calc ∑ k : ι, Complex.ballAutomorphism (finiteConformalBarycenter ζ) (ζ k)
        = ∑ k : ι, poincareReflection (finiteConformalBarycenter ζ) (ζ k) :=
          Finset.sum_congr rfl fun k _ ↦
            ballAutomorphism_complex_eq_poincareReflection
              (mem_ball_zero_iff.mp hc_mem) (mem_ball_zero_iff.mp (hζ k))
      _ = 0 := hsum_p
  exact eq_finiteHolomorphicBarycenter_of_sum_eq_zero hζ hc_mem hsum_b

private noncomputable def complexPhaseIsometry (θ : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  { toFun := fun z ↦ Complex.exp ((θ : ℂ) * Complex.I) * z
    invFun := fun z ↦ Complex.exp (-((θ : ℂ) * Complex.I)) * z
    map_add' := fun z w ↦ mul_add _ z w
    map_smul' := fun r z ↦ by
      simp only [Complex.real_smul, RingHom.id_apply]
      ring
    left_inv := fun z ↦ by
      dsimp only
      rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    right_inv := fun z ↦ by
      dsimp only
      rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    norm_map' := fun z ↦ by
      change ‖Complex.exp ((θ : ℂ) * Complex.I) * z‖ = ‖z‖
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] }

private lemma discMoebius_eq_poincareMoebius {θ : ℝ} {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    discMoebius θ a z = poincareMoebius (complexPhaseIsometry θ) a z := by
  rw [discMoebius_def, ← discReflection_def, ← poincareReflection_complex_eq_discReflection ha hz]
  rfl

private lemma integral_discMoebius_eq_zero_iff
    {D : Set ℂ} (hD_meas : NullMeasurableSet D (poincareMeasure ℂ))
    (hD_sub : D ⊆ ball (0 : ℂ) 1) (θ : ℝ) {c : ℂ} (hc : c ∈ ball (0 : ℂ) 1) :
    ∫ z in D, discMoebius θ c z ∂poincareMeasure ℂ = 0 ↔
      ∫ z in D, poincareReflection c z ∂poincareMeasure ℂ = 0 := by
  have hexp_ne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hcongr : ∀ᵐ z ∂poincareMeasure ℂ, z ∈ D →
      discMoebius θ c z = Complex.exp ((θ : ℂ) * Complex.I) * poincareReflection c z :=
    Filter.Eventually.of_forall fun z hzD ↦ by
      rw [discMoebius_def, ← discReflection_def,
        poincareReflection_complex_eq_discReflection
          (mem_ball_zero_iff.mp hc) (mem_ball_zero_iff.mp (hD_sub hzD))]
  rw [setIntegral_congr_ae₀ hD_meas hcongr, integral_const_mul, mul_eq_zero,
    or_iff_right_of_imp (fun h ↦ absurd h hexp_ne)]

private lemma sum_discMoebius_eq_zero_iff
    {ι : Type*} [Fintype ι] {ζ : ι → ℂ} (hζ : ∀ k, ζ k ∈ ball (0 : ℂ) 1)
    (θ : ℝ) {c : ℂ} (hc : c ∈ ball (0 : ℂ) 1) :
    ∑ k : ι, discMoebius θ c (ζ k) = 0 ↔ ∑ k : ι, poincareReflection c (ζ k) = 0 := by
  have hexp_ne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hsum : ∑ k : ι, discMoebius θ c (ζ k) =
      Complex.exp ((θ : ℂ) * Complex.I) * ∑ k : ι, poincareReflection c (ζ k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [discMoebius_def, ← discReflection_def,
      poincareReflection_complex_eq_discReflection
        (mem_ball_zero_iff.mp hc) (mem_ball_zero_iff.mp (hζ k))]
  rw [hsum, mul_eq_zero, or_iff_right_of_imp (fun h ↦ absurd h hexp_ne)]

/-- For a Lebesgue-measurable (`poincareMeasure`-null-measurable) subset `D ⊆ ball (0 : ℂ) 1` with
`0 < poincareMeasure ℂ D < ⊤`, there exists a unique point `c = conformalBarycenter ℂ D` in
`ball (0 : ℂ) 1` (independent of the rotation angle `θ`) such that
`∫ z in D, discMoebius θ c z ∂poincareMeasure ℂ = 0` for every `θ : ℝ`. -/
theorem theorem_1_1_disc_conformalBarycenter
    {D : Set ℂ} (hD_meas : NullMeasurableSet D (poincareMeasure ℂ))
    (hD_sub : D ⊆ ball (0 : ℂ) 1)
    (hD_pos : 0 < poincareMeasure ℂ D) (hD_fin : poincareMeasure ℂ D < ⊤) :
    ∃! c ∈ ball (0 : ℂ) 1, ∀ θ : ℝ, ∫ z in D, discMoebius θ c z ∂poincareMeasure ℂ = 0 := by
  obtain ⟨c₀, ⟨hc₀_mem, hc₀_int⟩, hc₀_uniq⟩ :=
    existsUnique_integral_poincareReflection_eq_zero hD_meas hD_sub hD_pos hD_fin
  refine ⟨c₀, ⟨hc₀_mem, fun θ ↦
    (integral_discMoebius_eq_zero_iff hD_meas hD_sub θ hc₀_mem).mpr hc₀_int⟩, ?_⟩
  rintro b ⟨hb_mem, hb_int⟩
  exact hc₀_uniq b ⟨hb_mem,
    (integral_discMoebius_eq_zero_iff hD_meas hD_sub 0 hb_mem).mp (hb_int 0)⟩

/-- Fixed-angle form of the planar conformal barycenter existence and uniqueness theorem: for each
`θ : ℝ`, there exists a unique `c ∈ ball (0 : ℂ) 1` such that
`∫ z in D, discMoebius θ c z ∂poincareMeasure ℂ = 0`. -/
theorem theorem_1_1_disc_conformalBarycenter_angle
    {D : Set ℂ} (hD_meas : NullMeasurableSet D (poincareMeasure ℂ))
    (hD_sub : D ⊆ ball (0 : ℂ) 1)
    (hD_pos : 0 < poincareMeasure ℂ D) (hD_fin : poincareMeasure ℂ D < ⊤) (θ : ℝ) :
    ∃! c ∈ ball (0 : ℂ) 1, ∫ z in D, discMoebius θ c z ∂poincareMeasure ℂ = 0 := by
  obtain ⟨c₀, ⟨hc₀_mem, hc₀_int⟩, hc₀_uniq⟩ :=
    existsUnique_integral_poincareReflection_eq_zero hD_meas hD_sub hD_pos hD_fin
  refine ⟨c₀, ⟨hc₀_mem, (integral_discMoebius_eq_zero_iff hD_meas hD_sub θ hc₀_mem).mpr hc₀_int⟩,
    ?_⟩
  rintro b ⟨hb_mem, hb_int⟩
  exact hc₀_uniq b ⟨hb_mem, (integral_discMoebius_eq_zero_iff hD_meas hD_sub θ hb_mem).mp hb_int⟩

/-- Under boundary logarithmic moment integrability, the unrenormalized planar hyperbolic potential
`bergmanPotential (poincareMeasure ℂ) A` has a unique global minimum on `ball (0 : ℂ) 1`, attained
at `conformalBarycenter ℂ A`. -/
theorem theorem_1_3_disc_potential_min
    {A : Set ℂ} (hA_meas : NullMeasurableSet A (poincareMeasure ℂ))
    (hA_sub : A ⊆ ball (0 : ℂ) 1)
    (hA_pos : 0 < poincareMeasure ℂ A) (hA_fin : poincareMeasure ℂ A < ⊤)
    (hA_log : IntegrableOn (fun z : ℂ ↦ Real.log (1 - ‖z‖ ^ 2)) A (poincareMeasure ℂ)) :
    (∃! z ∈ ball (0 : ℂ) 1,
      IsMinOn (bergmanPotential (poincareMeasure ℂ) A) (ball (0 : ℂ) 1) z) ∧
      IsMinOn (bergmanPotential (poincareMeasure ℂ) A) (ball (0 : ℂ) 1)
        (conformalBarycenter ℂ A) := by
  refine ⟨existsUnique_isMinOn_bergmanPotential hA_meas hA_sub hA_pos hA_fin hA_log, ?_⟩
  rw [conformalBarycenter_complex_eq_bergmanMeasureBarycenter hA_meas hA_sub hA_pos hA_fin]
  exact isMinOn_bergmanPotential_bergmanMeasureBarycenter hA_meas hA_sub hA_pos hA_fin hA_log

/-- Without boundary logarithmic moment integrability, the renormalized planar hyperbolic potential
`renormalizedBergmanPotential (poincareMeasure ℂ) A` has a unique global minimum on
`ball (0 : ℂ) 1`, attained at `conformalBarycenter ℂ A`. -/
theorem theorem_1_3_disc_renormalized_potential_min
    {A : Set ℂ} (hA_meas : NullMeasurableSet A (poincareMeasure ℂ))
    (hA_sub : A ⊆ ball (0 : ℂ) 1)
    (hA_pos : 0 < poincareMeasure ℂ A) (hA_fin : poincareMeasure ℂ A < ⊤) :
    (∃! z ∈ ball (0 : ℂ) 1,
      IsMinOn (renormalizedBergmanPotential (poincareMeasure ℂ) A) (ball (0 : ℂ) 1) z) ∧
      IsMinOn (renormalizedBergmanPotential (poincareMeasure ℂ) A) (ball (0 : ℂ) 1)
        (conformalBarycenter ℂ A) := by
  refine ⟨existsUnique_isMinOn_renormalizedBergmanPotential hA_meas hA_sub hA_pos hA_fin, ?_⟩
  rw [conformalBarycenter_complex_eq_bergmanMeasureBarycenter hA_meas hA_sub hA_pos hA_fin]
  exact isMinOn_renormalizedBergmanPotential_bergmanMeasureBarycenter hA_meas hA_sub hA_pos hA_fin

/-- Sharpness of boundary logarithmic moment integrability for the unrenormalized planar potential:
the Borel set `rapidBoundaryAnnuli ⊆ ball (0 : ℂ) 1` has strictly positive finite hyperbolic
measure, yet the unrenormalized potential kernel fails to be integrable at every point of
`ball (0 : ℂ) 1`. -/
theorem theorem_1_3_disc_potential_diverges_without_log_integrability :
    0 < poincareMeasure ℂ rapidBoundaryAnnuli ∧
      poincareMeasure ℂ rapidBoundaryAnnuli < ⊤ ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        ¬ IntegrableOn
          (fun w : ℂ ↦ Real.log ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - ⟪z, w⟫_ℂ‖ ^ 2))
          rapidBoundaryAnnuli (poincareMeasure ℂ) := by
  obtain ⟨hpos, hfin⟩ := poincareMeasure_rapidBoundaryAnnuli_pos_and_lt_top
  refine ⟨hpos, hfin, fun z hz ↦ ?_⟩
  rw [poincareMeasure_complex_eq_bergmanMeasure_aux]
  exact not_integrableOn_bergmanPotential_rapidBoundaryAnnuli hz

/-- For any nonempty finite tuple `ζ : ι → ℂ` in `ball (0 : ℂ) 1`, there exists an
orientation-preserving Möbius transformation `discMoebius θ c` centering `ζ`, unique up to
rotation around the origin (with uniquely determined center `c ∈ ball (0 : ℂ) 1`). -/
theorem theorem_1_4_disc_finite_conformalBarycenter
    {ι : Type*} [Fintype ι] [Nonempty ι] {ζ : ι → ℂ} (hζ : ∀ k, ζ k ∈ ball (0 : ℂ) 1) :
    (∃ (θ : ℝ) (c : ℂ), c ∈ ball (0 : ℂ) 1 ∧ ∑ k : ι, discMoebius θ c (ζ k) = 0) ∧
    (∀ (θ₁ θ₂ : ℝ) {c₁ c₂ : ℂ}, c₁ ∈ ball (0 : ℂ) 1 → c₂ ∈ ball (0 : ℂ) 1 →
      ∑ k : ι, discMoebius θ₁ c₁ (ζ k) = 0 →
      ∑ k : ι, discMoebius θ₂ c₂ (ζ k) = 0 →
      c₁ = c₂ ∧ ∃ φ : ℝ, ∀ z,
        discMoebius θ₂ c₂ z = Complex.exp (φ * Complex.I) * discMoebius θ₁ c₁ z) := by
  obtain ⟨c₀, ⟨hc₀_mem, hc₀_sum⟩, hc₀_uniq⟩ := existsUnique_sum_poincareReflection_eq_zero hζ
  refine ⟨⟨0, c₀, hc₀_mem, (sum_discMoebius_eq_zero_iff hζ 0 hc₀_mem).mpr hc₀_sum⟩, ?_⟩
  intro θ₁ θ₂ c₁ c₂ hc₁ hc₂ hsum₁ hsum₂
  have hc₁_eq : c₁ = c₀ :=
    hc₀_uniq c₁ ⟨hc₁, (sum_discMoebius_eq_zero_iff hζ θ₁ hc₁).mp hsum₁⟩
  have hc₂_eq : c₂ = c₀ :=
    hc₀_uniq c₂ ⟨hc₂, (sum_discMoebius_eq_zero_iff hζ θ₂ hc₂).mp hsum₂⟩
  have hc12 : c₁ = c₂ := hc₁_eq.trans hc₂_eq.symm
  refine ⟨hc12, θ₂ - θ₁, fun z ↦ ?_⟩
  subst hc12
  rw [discMoebius_def, discMoebius_def, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Fixed-angle form of the finite-set planar conformal barycenter theorem: for each `θ : ℝ`,
there exists a unique `c ∈ ball (0 : ℂ) 1` such that `∑ k : ι, discMoebius θ c (ζ k) = 0`. -/
theorem theorem_1_4_disc_finite_conformalBarycenter_angle
    {ι : Type*} [Fintype ι] [Nonempty ι] {ζ : ι → ℂ} (hζ : ∀ k, ζ k ∈ ball (0 : ℂ) 1) (θ : ℝ) :
    ∃! c ∈ ball (0 : ℂ) 1, ∑ k : ι, discMoebius θ c (ζ k) = 0 := by
  obtain ⟨c₀, ⟨hc₀_mem, hc₀_sum⟩, hc₀_uniq⟩ := existsUnique_sum_poincareReflection_eq_zero hζ
  refine ⟨c₀, ⟨hc₀_mem, (sum_discMoebius_eq_zero_iff hζ θ hc₀_mem).mpr hc₀_sum⟩, ?_⟩
  rintro b ⟨hb_mem, hb_sum⟩
  exact hc₀_uniq b ⟨hb_mem, (sum_discMoebius_eq_zero_iff hζ θ hb_mem).mp hb_sum⟩

/-- The finite disc potential `finiteBergmanPotential ζ` has a unique global minimum on
`ball (0 : ℂ) 1`, attained at `finiteConformalBarycenter ζ`. -/
theorem theorem_1_6_disc_finite_potential_min
    {ι : Type*} [Fintype ι] [Nonempty ι] {ζ : ι → ℂ} (hζ : ∀ k, ζ k ∈ ball (0 : ℂ) 1) :
    (∃! z ∈ ball (0 : ℂ) 1, IsMinOn (finiteBergmanPotential ζ) (ball (0 : ℂ) 1) z) ∧
      IsMinOn (finiteBergmanPotential ζ) (ball (0 : ℂ) 1) (finiteConformalBarycenter ζ) := by
  have hmin := isMinOn_finiteBergmanPotential_finiteHolomorphicBarycenter hζ
  rw [← finiteConformalBarycenter_complex_eq_finiteHolomorphicBarycenter_aux hζ] at hmin
  refine ⟨⟨finiteConformalBarycenter ζ,
    ⟨finiteConformalBarycenter_mem_ball (existsUnique_sum_poincareReflection_eq_zero hζ), hmin⟩,
    fun b ⟨hb_mem, hb_min⟩ ↦ ?_⟩, hmin⟩
  have huniq := ((corollary_t2_bergmanAut_centered hζ).2.2 (LinearIsometryEquiv.refl ℂ ℂ)
    (finiteHolomorphicBarycenter_mem_ball (existsUnique_sum_ballAutomorphism_eq_zero hζ))
    (by simpa [bergmanAut_def] using sum_ballAutomorphism_finiteHolomorphicBarycenter hζ)).2
    b hb_mem hb_min
  rwa [← finiteConformalBarycenter_complex_eq_finiteHolomorphicBarycenter_aux hζ] at huniq

/-- Conformal invariance of the planar conformal barycenter under any orientation-preserving Möbius
transformation `discMoebius θ a` (`a ∈ ball (0 : ℂ) 1`), for every `poincareMeasure`-null-measurable
subset `D ⊆ ball (0 : ℂ) 1` with `0 < poincareMeasure ℂ D < ⊤`. -/
theorem theorem_1_7_disc_conformal_invariance
    (θ : ℝ) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    {D : Set ℂ} (hD_meas : NullMeasurableSet D (poincareMeasure ℂ))
    (hD_sub : D ⊆ ball (0 : ℂ) 1)
    (hD_pos : 0 < poincareMeasure ℂ D) (hD_fin : poincareMeasure ℂ D < ⊤) :
    conformalBarycenter ℂ (discMoebius θ a '' D) = discMoebius θ a (conformalBarycenter ℂ D) := by
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hc_mem : conformalBarycenter ℂ D ∈ ball (0 : ℂ) 1 :=
    conformalBarycenter_mem_ball hD_meas hD_sub hD_pos hD_fin
  have himg_eq : discMoebius θ a '' D = poincareMoebius (complexPhaseIsometry θ) a '' D := by
    ext w
    simp only [mem_image]
    constructor
    · rintro ⟨z, hzD, rfl⟩
      exact ⟨z, hzD, (discMoebius_eq_poincareMoebius ha' (mem_ball_zero_iff.mp (hD_sub hzD))).symm⟩
    · rintro ⟨z, hzD, rfl⟩
      exact ⟨z, hzD, discMoebius_eq_poincareMoebius ha' (mem_ball_zero_iff.mp (hD_sub hzD))⟩
  rw [himg_eq, discMoebius_eq_poincareMoebius ha' (mem_ball_zero_iff.mp hc_mem)]
  exact conformalBarycenter_image_poincareMoebius (complexPhaseIsometry θ) ha
    hD_meas hD_sub hD_pos hD_fin

end PlanarIntroduction

/-! ### Section 6 Barycenter and Minimizer Completions -/

section Section6Completions

private lemma ellipseDomain_subset_closedBall_half :
    ellipseDomain ⊆ closedBall (0 : ℂ) (1 / 2) := by
  intro z hz
  rw [mem_ellipseDomain] at hz
  rw [mem_closedBall_zero_iff]
  have hnsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  nlinarith [norm_nonneg z, sq_nonneg z.re, sq_nonneg z.im]

private lemma volume_ellipseDomain_pos_and_lt_top :
    0 < volume ellipseDomain ∧ volume ellipseDomain < ⊤ := by
  refine ⟨isOpen_ellipseDomain.measure_pos volume ⟨0, by simp [mem_ellipseDomain]⟩, ?_⟩
  exact (measure_mono ellipseDomain_subset_closedBall_half).trans_lt measure_closedBall_lt_top

private lemma poincareMeasure_ellipseDomain_pos_and_lt_top :
    0 < poincareMeasure ℂ ellipseDomain ∧ poincareMeasure ℂ ellipseDomain < ⊤ := by
  obtain ⟨hvol_pos, hvol_fin⟩ := volume_ellipseDomain_pos_and_lt_top
  have hmeas_eq : poincareMeasure ℂ ellipseDomain =
      ∫⁻ z in ellipseDomain, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (-(2 : ℝ))) ∂volume := by
    rw [poincareMeasure_def, Measure.restrict_apply isOpen_ellipseDomain.measurableSet,
      inter_eq_left.mpr ellipseDomain_subset_unitDisc,
      withDensity_apply _ isOpen_ellipseDomain.measurableSet]
    simp [Complex.finrank_real_complex]
  have hbounds : ∀ z ∈ ellipseDomain,
      (1 : ℝ) ≤ (1 - ‖z‖ ^ 2) ^ (-(2 : ℝ)) ∧ (1 - ‖z‖ ^ 2) ^ (-(2 : ℝ)) ≤ 16 / 9 := by
    intro z hz
    have hzh : ‖z‖ ≤ 1 / 2 := mem_closedBall_zero_iff.mp (ellipseDomain_subset_closedBall_half hz)
    have h1_lo : 3 / 4 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have h1_hi : 1 - ‖z‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖z‖]
    have h1_pos : 0 < 1 - ‖z‖ ^ 2 := by linarith
    rw [Real.rpow_neg h1_pos.le, Real.rpow_two]
    refine ⟨(one_le_inv₀ (sq_pos_of_pos h1_pos)).mpr (by nlinarith), ?_⟩
    have hsq_lo : (9 / 16 : ℝ) ≤ (1 - ‖z‖ ^ 2) ^ 2 := by nlinarith
    exact (inv_anti₀ (by norm_num) hsq_lo).trans_eq (by norm_num)
  rw [hmeas_eq]
  constructor
  · calc (0 : ENNReal) < volume ellipseDomain := hvol_pos
      _ = ∫⁻ _ in ellipseDomain, (1 : ENNReal) ∂volume := by rw [setLIntegral_const, one_mul]
      _ ≤ ∫⁻ z in ellipseDomain, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (-(2 : ℝ))) ∂volume :=
          setLIntegral_mono' isOpen_ellipseDomain.measurableSet fun z hz ↦ by
            simpa using ENNReal.ofReal_le_ofReal (hbounds z hz).1
  · calc ∫⁻ z in ellipseDomain, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (-(2 : ℝ))) ∂volume
        ≤ ∫⁻ _ in ellipseDomain, ENNReal.ofReal (16 / 9 : ℝ) ∂volume :=
          setLIntegral_mono' isOpen_ellipseDomain.measurableSet fun z hz ↦
            ENNReal.ofReal_le_ofReal (hbounds z hz).2
      _ = ENNReal.ofReal (16 / 9 : ℝ) * volume ellipseDomain := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_fin

private lemma isOpen_eggDomain : IsOpen eggDomain := by
  have hnorm_half : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hcont : ContinuousOn (discReflection (1 / 2 : ℂ)) (ball (0 : ℂ) 1) := by
    rw [show discReflection (1 / 2 : ℂ) =
      fun z ↦ ((1 / 2 : ℂ) - z) / (1 - starRingEnd ℂ (1 / 2 : ℂ) * z) from
        funext (discReflection_def (1 / 2 : ℂ))]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz ↦
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_ball_zero_iff.mp hz).le hnorm_half
  have heq : eggDomain = ball (0 : ℂ) 1 ∩ discReflection (1 / 2 : ℂ) ⁻¹' ellipseDomain := by
    ext z
    simp only [eggDomain_def, mem_image, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp (ellipseDomain_subset_unitDisc hw)
      exact ⟨mapsTo_discReflection_unitDisc hnorm_half (ellipseDomain_subset_unitDisc hw),
        by rwa [discReflection_involutive hnorm_half hw1]⟩
    · rintro ⟨hz, hpre⟩
      exact ⟨discReflection (1 / 2 : ℂ) z, hpre,
        discReflection_involutive hnorm_half (mem_ball_zero_iff.mp hz)⟩
  rw [heq]
  exact hcont.isOpen_inter_preimage isOpen_ball isOpen_ellipseDomain

private lemma volume_eggDomain_pos_and_lt_top :
    0 < volume eggDomain ∧ volume eggDomain < ⊤ := by
  have hmem : (1 / 2 : ℂ) ∈ eggDomain := by
    rw [mem_eggDomain]
    exact ⟨0, by simp [mem_ellipseDomain], discReflection_zero_right _⟩
  refine ⟨isOpen_eggDomain.measure_pos volume ⟨1 / 2, hmem⟩, ?_⟩
  exact (measure_mono eggDomain_subset_unitDisc).trans_lt measure_ball_lt_top

/-- The conformal barycenter of the origin-symmetric ellipse `ellipseDomain` is `0`. -/
theorem conformalBarycenter_ellipseDomain : conformalBarycenter ℂ ellipseDomain = 0 := by
  obtain ⟨hpos, hfin⟩ := poincareMeasure_ellipseDomain_pos_and_lt_top
  have hmeas : NullMeasurableSet ellipseDomain (poincareMeasure ℂ) :=
    isOpen_ellipseDomain.measurableSet.nullMeasurableSet
  have hneg_eq : ∀ z ∈ ellipseDomain, poincareReflection (0 : ℂ) z = -z := fun z hz ↦ by
    rw [poincareReflection_complex_eq_discReflection (by simp)
      (mem_ball_zero_iff.mp (ellipseDomain_subset_unitDisc hz)), discReflection_zero_left]
  have himg_self : poincareMoebius (LinearIsometryEquiv.refl ℝ ℂ) (0 : ℂ) '' ellipseDomain =
      ellipseDomain := by
    ext w
    simp only [mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hmoeb : poincareMoebius (LinearIsometryEquiv.refl ℝ ℂ) (0 : ℂ) z = -z := by
        simp [poincareMoebius_def]
      rw [hmoeb]
      exact (neg_mem_ellipseDomain z).mp hz
    · intro hw
      refine ⟨-w, (neg_mem_ellipseDomain w).mp hw, ?_⟩
      have hmoeb : poincareMoebius (LinearIsometryEquiv.refl ℝ ℂ) (0 : ℂ) (-w) = -(-w) := by
        simp [poincareMoebius_def]
      rw [hmoeb, neg_neg]
  have hint_id : ∫ z in ellipseDomain, z ∂poincareMeasure ℂ = 0 := by
    have hch := integral_image_poincareMoebius_poincareMeasure_nullMeasurable
      (LinearIsometryEquiv.refl ℝ ℂ) (mem_ball_self zero_lt_one)
      hmeas ellipseDomain_subset_unitDisc (f := fun z : ℂ ↦ z)
    rw [himg_self] at hch
    have hcongr : ∀ᵐ z ∂poincareMeasure ℂ, z ∈ ellipseDomain →
        poincareMoebius (LinearIsometryEquiv.refl ℝ ℂ) (0 : ℂ) z = -z :=
      Filter.Eventually.of_forall fun _ _ ↦ by
        simp [poincareMoebius_def]
    rw [setIntegral_congr_ae₀ hmeas hcongr, integral_neg] at hch
    exact CharZero.eq_neg_self_iff.mp hch
  have hint0 : ∫ z in ellipseDomain, poincareReflection (0 : ℂ) z ∂poincareMeasure ℂ = 0 := by
    rw [setIntegral_congr_ae₀ hmeas (Filter.Eventually.of_forall hneg_eq), integral_neg, hint_id,
      neg_zero]
  exact (eq_conformalBarycenter_of_integral_eq_zero hmeas ellipseDomain_subset_unitDisc hpos hfin
    (mem_ball_self zero_lt_one) hint0).symm

/-- The Lebesgue-measure Poincaré barycenter of `ellipseDomain` is `0`. -/
theorem poincareMeasureBarycenter_volume_ellipseDomain :
    poincareMeasureBarycenter volume ellipseDomain = 0 := by
  obtain ⟨hpos, hfin⟩ := volume_ellipseDomain_pos_and_lt_top
  have hmeas : NullMeasurableSet ellipseDomain volume :=
    isOpen_ellipseDomain.measurableSet.nullMeasurableSet
  have hneg_eq : ∀ z ∈ ellipseDomain, poincareReflection (0 : ℂ) z = -z := fun z hz ↦ by
    rw [poincareReflection_complex_eq_discReflection (by simp)
      (mem_ball_zero_iff.mp (ellipseDomain_subset_unitDisc hz)), discReflection_zero_left]
  have hint0 : ∫ z in ellipseDomain, poincareReflection (0 : ℂ) z ∂volume = 0 := by
    rw [setIntegral_congr_ae₀ hmeas (Filter.Eventually.of_forall hneg_eq), integral_neg,
      integral_ellipseDomain_id, neg_zero]
  exact (eq_poincareMeasureBarycenter_of_integral_eq_zero hmeas ellipseDomain_subset_unitDisc
    hpos hfin (mem_ball_self zero_lt_one) hint0).symm

/-- By conformal invariance, the conformal barycenter of `eggDomain` is `1 / 2`. -/
theorem conformalBarycenter_eggDomain : conformalBarycenter ℂ eggDomain = (1 / 2 : ℂ) := by
  obtain ⟨hpos, hfin⟩ := poincareMeasure_ellipseDomain_pos_and_lt_top
  have ha : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hegg : eggDomain = discMoebius 0 (1 / 2 : ℂ) '' ellipseDomain := by
    rw [eggDomain_def]
    congr 1
    ext z
    exact (discMoebius_zero_angle (1 / 2 : ℂ) z).symm
  rw [hegg, theorem_1_7_disc_conformal_invariance 0 ha
    isOpen_ellipseDomain.measurableSet.nullMeasurableSet ellipseDomain_subset_unitDisc hpos hfin,
    conformalBarycenter_ellipseDomain, discMoebius_zero_angle, discReflection_zero_right]

/-- The Lebesgue-measure Poincaré barycenter of `eggDomain` is strictly different from `1 / 2`. -/
theorem poincareMeasureBarycenter_volume_eggDomain_ne_half :
    poincareMeasureBarycenter volume eggDomain ≠ (1 / 2 : ℂ) := by
  intro heq
  obtain ⟨hpos, hfin⟩ := volume_eggDomain_pos_and_lt_top
  have hmeas : NullMeasurableSet eggDomain volume :=
    isOpen_eggDomain.measurableSet.nullMeasurableSet
  have hint := integral_poincareReflection_poincareMeasureBarycenter
    hmeas eggDomain_subset_unitDisc hpos hfin
  rw [heq] at hint
  have hcongr : ∀ᵐ z ∂volume, z ∈ eggDomain →
      poincareReflection (1 / 2 : ℂ) z = discReflection (1 / 2 : ℂ) z :=
    Filter.Eventually.of_forall fun z hz ↦
      poincareReflection_complex_eq_discReflection (by norm_num)
        (mem_ball_zero_iff.mp (eggDomain_subset_unitDisc hz))
  rw [setIntegral_congr_ae₀ hmeas hcongr] at hint
  exact eggDomain_integral_ne_zero hint

/-- The Lebesgue-measure Poincaré barycenter is not conformally invariant: mapping `ellipseDomain`
by `discReflection (1 / 2)` does not send its Lebesgue barycenter `0` to the Lebesgue barycenter
of the image `eggDomain`. -/
theorem poincareMeasureBarycenter_volume_not_conformal_invariant :
    poincareMeasureBarycenter volume (discReflection (1 / 2 : ℂ) '' ellipseDomain) ≠
      discReflection (1 / 2 : ℂ) (poincareMeasureBarycenter volume ellipseDomain) := by
  rw [← eggDomain_def, poincareMeasureBarycenter_volume_ellipseDomain, discReflection_zero_right]
  exact poincareMeasureBarycenter_volume_eggDomain_ne_half

private lemma norm_one_sub_inner_eq_norm_one_sub_mul_conj (z w : ℂ) :
    ‖1 - ⟪z, w⟫_ℂ‖ = ‖1 - z * starRingEnd ℂ w‖ := by
  rw [RCLike.inner_apply, ← Complex.norm_conj (1 - w * starRingEnd ℂ z)]
  simp [mul_comm]

/-- For two points `z₁, z₂ ∈ ball (0 : ℂ) 1` with `z₁ + z₂ ≠ 0`, the finite conformal barycenter
`finiteConformalBarycenter ![z₁, z₂]` equals the explicit interior quadratic root
`twoPointCritIn z₁ z₂`. -/
theorem finiteConformalBarycenter_twoPoint_eq_twoPointCritIn
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) (hadd : z₁ + z₂ ≠ 0) :
    finiteConformalBarycenter ![z₁, z₂] = twoPointCritIn z₁ z₂ := by
  have hζ : ∀ k : Fin 2, ![z₁, z₂] k ∈ ball (0 : ℂ) 1 := Fin.forall_fin_two.mpr ⟨hz₁, hz₂⟩
  have hc : twoPointCritIn z₁ z₂ ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (norm_twoPointCritIn_lt_one hz₁ hz₂ hadd)
  have hsum : ∑ k : Fin 2, poincareReflection (twoPointCritIn z₁ z₂) (![z₁, z₂] k) = 0 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [poincareReflection_complex_eq_discReflection (mem_ball_zero_iff.mp hc)
        (mem_ball_zero_iff.mp hz₁),
      poincareReflection_complex_eq_discReflection (mem_ball_zero_iff.mp hc)
        (mem_ball_zero_iff.mp hz₂)]
    exact discReflection_twoPointCritIn_add_eq_zero hz₁ hz₂ hadd
  exact (eq_finiteConformalBarycenter_of_sum_eq_zero hζ hc hsum).symm

/-- For antipodal points `z₁, z₂ ∈ ball (0 : ℂ) 1` with `z₁ + z₂ = 0`, the finite conformal
barycenter `finiteConformalBarycenter ![z₁, z₂]` is `0`. -/
theorem finiteConformalBarycenter_twoPoint_eq_zero
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) (hadd : z₁ + z₂ = 0) :
    finiteConformalBarycenter ![z₁, z₂] = 0 := by
  have hζ : ∀ k : Fin 2, ![z₁, z₂] k ∈ ball (0 : ℂ) 1 := Fin.forall_fin_two.mpr ⟨hz₁, hz₂⟩
  have hsum : ∑ k : Fin 2, poincareReflection (0 : ℂ) (![z₁, z₂] k) = 0 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [poincareReflection_complex_eq_discReflection (by simp) (mem_ball_zero_iff.mp hz₁),
      poincareReflection_complex_eq_discReflection (by simp) (mem_ball_zero_iff.mp hz₂),
      discReflection_zero_left, discReflection_zero_left]
    linear_combination -hadd
  exact (eq_finiteConformalBarycenter_of_sum_eq_zero hζ (mem_ball_self zero_lt_one) hsum).symm

/-- For two points `z₁, z₂ ∈ ball (0 : ℂ) 1` with `z₁ + z₂ ≠ 0`, `twoPointCritIn z₁ z₂` is a
global minimizer of `twoPointDiscPotential z₁ z₂` on `ball (0 : ℂ) 1`. -/
theorem isMinOn_twoPointDiscPotential_twoPointCritIn
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) (hadd : z₁ + z₂ ≠ 0) :
    IsMinOn (twoPointDiscPotential z₁ z₂) (ball (0 : ℂ) 1) (twoPointCritIn z₁ z₂) := by
  have hζ : ∀ k : Fin 2, ![z₁, z₂] k ∈ ball (0 : ℂ) 1 := Fin.forall_fin_two.mpr ⟨hz₁, hz₂⟩
  have hmin := (theorem_1_6_disc_finite_potential_min hζ).2
  rw [finiteConformalBarycenter_twoPoint_eq_twoPointCritIn hz₁ hz₂ hadd] at hmin
  have hscale : ∀ z : ℂ, twoPointDiscPotential z₁ z₂ z =
      (1 / 2 : ℝ) * finiteBergmanPotential ![z₁, z₂] z := fun z ↦ by
    rw [twoPointDiscPotential_def, finiteBergmanPotential_def, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      norm_one_sub_inner_eq_norm_one_sub_mul_conj]
    ring
  intro z hz
  change twoPointDiscPotential z₁ z₂ (twoPointCritIn z₁ z₂) ≤ twoPointDiscPotential z₁ z₂ z
  rw [hscale, hscale]
  have hle : finiteBergmanPotential ![z₁, z₂] (twoPointCritIn z₁ z₂) ≤
      finiteBergmanPotential ![z₁, z₂] z := hmin hz
  linarith

/-- The finite conformal barycenter of the three points `1 / 2`, `I / 2`, `0` equals the explicit
closed-form Cardano point `threePointExampleBarycenter`. -/
theorem finiteConformalBarycenter_threePointExample :
    finiteConformalBarycenter ![(1 / 2 : ℂ), Complex.I / 2, 0] = threePointExampleBarycenter := by
  have hz₁ : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hz₂ : (Complex.I / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_I]; norm_num
  have hz₃ : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hζ : ∀ k : Fin 3, ![(1 / 2 : ℂ), Complex.I / 2, 0] k ∈ ball (0 : ℂ) 1 := by
    intro k; fin_cases k <;> assumption
  have hc : threePointExampleBarycenter ∈ ball (0 : ℂ) 1 :=
    threePointExampleBarycenter_mem_unitDisc
  have hsum : ∑ k : Fin 3,
      poincareReflection threePointExampleBarycenter (![(1 / 2 : ℂ), Complex.I / 2, 0] k) = 0 := by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    rw [poincareReflection_complex_eq_discReflection (mem_ball_zero_iff.mp hc)
        (mem_ball_zero_iff.mp hz₁),
      poincareReflection_complex_eq_discReflection (mem_ball_zero_iff.mp hc)
        (mem_ball_zero_iff.mp hz₂),
      poincareReflection_complex_eq_discReflection (mem_ball_zero_iff.mp hc)
        (mem_ball_zero_iff.mp hz₃)]
    linear_combination discReflection_threePointExampleBarycenter_sum
  exact (eq_finiteConformalBarycenter_of_sum_eq_zero hζ hc hsum).symm

/-- `threePointExampleBarycenter` is a global minimizer of
`threePointDiscPotential (1 / 2) (I / 2) 0` on `ball (0 : ℂ) 1`. -/
theorem isMinOn_threePointDiscPotential_threePointExampleBarycenter :
    IsMinOn (threePointDiscPotential (1 / 2 : ℂ) (Complex.I / 2) 0)
      (ball (0 : ℂ) 1) threePointExampleBarycenter := by
  have hz₁ : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hz₂ : (Complex.I / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_I]; norm_num
  have hz₃ : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hζ : ∀ k : Fin 3, ![(1 / 2 : ℂ), Complex.I / 2, 0] k ∈ ball (0 : ℂ) 1 := by
    intro k; fin_cases k <;> assumption
  have hmin := (theorem_1_6_disc_finite_potential_min hζ).2
  rw [finiteConformalBarycenter_threePointExample] at hmin
  have hscale : ∀ z : ℂ, threePointDiscPotential (1 / 2 : ℂ) (Complex.I / 2) 0 z =
      (1 / 3 : ℝ) * finiteBergmanPotential ![(1 / 2 : ℂ), Complex.I / 2, 0] z := fun z ↦ by
    rw [threePointDiscPotential_def, finiteBergmanPotential_def, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, norm_one_sub_inner_eq_norm_one_sub_mul_conj]
    ring
  intro z hz
  change threePointDiscPotential (1 / 2 : ℂ) (Complex.I / 2) 0 threePointExampleBarycenter ≤
    threePointDiscPotential (1 / 2 : ℂ) (Complex.I / 2) 0 z
  rw [hscale, hscale]
  have hle : finiteBergmanPotential ![(1 / 2 : ℂ), Complex.I / 2, 0] threePointExampleBarycenter ≤
      finiteBergmanPotential ![(1 / 2 : ℂ), Complex.I / 2, 0] z := hmin hz
  linarith

end Section6Completions

end Papers.arxiv_2410_02257
