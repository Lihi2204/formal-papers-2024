module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Jacimovic, David Kalaj, "Conformal
   and holomorphic barycenters in hyperbolic balls", arXiv:2410.02257,
   https://arxiv.org/abs/2410.02257. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02257.BergmanBarycenter
public import Papers.arxiv_2410_02257.PoincareBarycenter
public import Papers.arxiv_2410_02257.DiscExamples

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Comparison of Conformal and Holomorphic Barycenters and Symmetry at Zero

This module formalizes all four parts of **Remark 5.7** (`\ref{Rem_conf_hol}`) of Vladimir
Jaćimović and David Kalaj, *"Conformal and holomorphic barycenters in hyperbolic balls"*
(`arXiv:2410.02257`), proved under standard Lean axioms:

1. **Coincidence in `ℂ` (`2m = n = 2`)**: the Poincaré and Bergman invariant volume measures
   coincide (`poincareMeasure_complex_eq_bergmanMeasure`), the Poincaré reflection, Rudin's
   holomorphic ball automorphism, and the planar disc reflection coincide on the open unit disc
   (`ballAutomorphism_complex_eq_discReflection`, `poincareReflection_complex_eq_ballAutomorphism`),
   and conformal and holomorphic barycenters agree identically for both sets and finite tuples
   (`conformalBarycenter_complex_eq_holomorphicBarycenter`,
   `finiteConformalBarycenter_complex_eq_finiteHolomorphicBarycenter`).
2. **Separation in `ℂ²` (`m = 2 > 1`)**: conformal and holomorphic barycenters separate on a
   two-point configuration (`finiteConformalBarycenter_ne_finiteHolomorphicBarycenter_two_point`),
   Möbius reflections and holomorphic automorphisms are distinct mappings
   (`poincareReflection_ne_ballAutomorphism_fin_two`), and the Poincaré and Bergman metrics are
   not bi-Lipschitz equivalent (`poincareDist_not_bilipschitz_bergmanDist`).
3. **Odd real dimensions**: every nontrivial finite-dimensional complex inner product space has
   positive even real dimension (`even_finrank_real_of_innerProductSpace_complex`), so odd
   real-dimensional Euclidean balls admit only conformal (and not holomorphic) barycenters.
4. **Symmetry at the origin**: any null-measurable origin-symmetric subset `D ⊆ ball (0 : E) 1`
   of finite positive measure has conformal, holomorphic, and Lebesgue-measure Poincaré barycenter
   equal to `0` (`conformalBarycenter_eq_zero_of_neg_mem`,
   `holomorphicBarycenter_eq_zero_of_neg_mem`,
   `poincareMeasureBarycenter_volume_eq_zero_of_neg_mem`), with no boundary logarithmic moment
   assumption.

## Main declarations

* `Papers.arxiv_2410_02257.poincareMeasure_complex_eq_bergmanMeasure`,
  `Papers.arxiv_2410_02257.ballAutomorphism_complex_eq_discReflection`,
  `Papers.arxiv_2410_02257.poincareReflection_complex_eq_ballAutomorphism`,
  `Papers.arxiv_2410_02257.conformalBarycenter_complex_eq_holomorphicBarycenter`,
  `Papers.arxiv_2410_02257.finiteConformalBarycenter_complex_eq_finiteHolomorphicBarycenter`:
  Remark 5.7(1–2) coincidence on `ℂ`.
* `Papers.arxiv_2410_02257.finiteConformalBarycenter_ne_finiteHolomorphicBarycenter_two_point`,
  `Papers.arxiv_2410_02257.poincareReflection_ne_ballAutomorphism_fin_two`,
  `Papers.arxiv_2410_02257.poincareDist_not_bilipschitz_bergmanDist`:
  Remark 5.7(2) separation of barycenters, automorphisms, and metrics on `ℂ²`.
* `Papers.arxiv_2410_02257.even_finrank_real_of_innerProductSpace_complex`:
  Remark 5.7(3) evenness of real dimension for complex inner product spaces.
* `Papers.arxiv_2410_02257.conformalBarycenter_eq_zero_of_neg_mem`,
  `Papers.arxiv_2410_02257.holomorphicBarycenter_eq_zero_of_neg_mem`,
  `Papers.arxiv_2410_02257.poincareMeasureBarycenter_volume_eq_zero_of_neg_mem`:
  Remark 5.7(4) barycenter at `0` for origin-symmetric sets.

## Source correspondence

* `\ref{Rem_conf_hol}` (Section 5, Remark 5.7(1)–(4)): all declarations in this module.
-/

public section

namespace Papers.arxiv_2410_02257

open Filter MeasureTheory Metric Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Topology

/-! ### Part (1): Coincidence of Conformal and Holomorphic Notions in `ℂ` -/

section CoincidenceComplex

/-- On `ℂ` (`2m = n = 2`), the Poincaré and Bergman hyperbolic volume measures agree identically
(`dΛ(z) = dλ(z) / (1 - |z|²)²`). -/
theorem poincareMeasure_complex_eq_bergmanMeasure :
    poincareMeasure ℂ = bergmanMeasure ℂ := by
  rw [poincareMeasure_def, bergmanMeasure_def]
  have hfinrank : Module.finrank ℝ ℂ = Module.finrank ℂ ℂ + 1 := by
    rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin, Module.finrank_self]
  simp [hfinrank]

/-- On `ℂ`, Rudin's holomorphic ball automorphism `Complex.ballAutomorphism a z` agrees with the
planar disc reflection `discReflection a z = (a - z) / (1 - conj a * z)`. -/
theorem ballAutomorphism_complex_eq_discReflection (a z : ℂ) :
    Complex.ballAutomorphism a z = discReflection a z := by
  rw [discReflection_def]
  by_cases ha0 : a = 0
  · subst ha0
    rw [Complex.ballAutomorphism_def, Complex.ballProjCLM_zero]
    simp
  · rw [Complex.ballAutomorphism_def, Complex.ballProjCLM_apply]
    simp only [RCLike.inner_apply, Complex.ofReal_pow]
    have hnum : a - (((‖a‖ : ℂ) ^ 2)⁻¹ * (z * starRingEnd ℂ a)) • a -
        ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ) •
          (z - (((‖a‖ : ℂ) ^ 2)⁻¹ * (z * starRingEnd ℂ a)) • a) = a - z := by
      have ha_sq : ((‖a‖ : ℂ) ^ 2) = a * starRingEnd ℂ a := by
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
        apply Complex.ext
        · simp [Complex.normSq_apply]
        · simp [Complex.normSq_apply]; ring
      rw [smul_eq_mul, smul_eq_mul, ha_sq]
      have hca_c : starRingEnd ℂ a ≠ 0 :=
        (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr ha0
      field_simp [ha0, hca_c]
      ring
    rw [hnum, smul_eq_mul, inv_mul_eq_div, mul_comm z (starRingEnd ℂ a)]

/-- On the open unit disc of `ℂ`, the Poincaré Möbius reflection `poincareReflection a z` coincides
with Rudin's holomorphic ball automorphism `Complex.ballAutomorphism a z`. -/
theorem poincareReflection_complex_eq_ballAutomorphism {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    poincareReflection a z = Complex.ballAutomorphism a z := by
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
  rw [poincareReflection_def, ballAutomorphism_complex_eq_discReflection, discReflection_def]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_sub, Complex.ofReal_one]
  rw [inv_mul_eq_div, div_eq_div_iff hden_ne hd, hden_eq]
  simp only [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
  apply Complex.ext <;>
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring

/-- On `ℂ` (`2m = n = 2`), conformal and holomorphic barycenters of sets coincide identically. -/
theorem conformalBarycenter_complex_eq_holomorphicBarycenter (D : Set ℂ) :
    conformalBarycenter ℂ D = holomorphicBarycenter ℂ D := by
  classical
  rw [conformalBarycenter_def, holomorphicBarycenter_def,
    poincareMeasureBarycenter_def, bergmanMeasureBarycenter_def,
    poincareMeasure_complex_eq_bergmanMeasure]
  have hae : ∀ᵐ y ∂((bergmanMeasure ℂ).restrict D), y ∈ ball (0 : ℂ) 1 :=
    ae_mono Measure.restrict_le_self (ae_restrict_mem measurableSet_ball)
  set μ : Measure ℂ := bergmanMeasure ℂ
  have hmeas_eq : ∀ a ∈ ball (0 : ℂ) 1,
      ∫ y in D, poincareReflection a y ∂μ =
        ∫ y in D, Complex.ballAutomorphism a y ∂μ := fun a ha ↦
    integral_congr_ae (hae.mono fun y hy ↦
      poincareReflection_complex_eq_ballAutomorphism (mem_ball_zero_iff.mp ha)
        (mem_ball_zero_iff.mp hy))
  have hex_iff :
      (∃! a ∈ ball (0 : ℂ) 1, ∫ y in D, poincareReflection a y ∂μ = 0) ↔
        (∃! a ∈ ball (0 : ℂ) 1, ∫ y in D, Complex.ballAutomorphism a y ∂μ = 0) := by
    refine ⟨fun ⟨a, ⟨ha, h1⟩, hu⟩ ↦ ⟨a, ⟨ha, by rwa [← hmeas_eq a ha]⟩, fun b ⟨hb, h2⟩ ↦
      hu b ⟨hb, by rwa [hmeas_eq b hb]⟩⟩,
      fun ⟨a, ⟨ha, h1⟩, hu⟩ ↦ ⟨a, ⟨ha, by rwa [hmeas_eq a ha]⟩, fun b ⟨hb, h2⟩ ↦
      hu b ⟨hb, by rwa [← hmeas_eq b hb]⟩⟩⟩
  by_cases hex : ∃! a ∈ ball (0 : ℂ) 1, ∫ y in D, poincareReflection a y ∂μ = 0
  · have hex' := hex_iff.mp hex
    simp only [hex, hex', dite_eq_left]
    exact (hex.choose_spec.2 hex'.choose
      ⟨hex'.choose_spec.1.1, (hmeas_eq _ hex'.choose_spec.1.1).trans hex'.choose_spec.1.2⟩).symm
  · have hex' : ¬ ∃! a ∈ ball (0 : ℂ) 1,
        ∫ y in D, Complex.ballAutomorphism a y ∂μ = 0 := fun h ↦ hex (hex_iff.mpr h)
    simp only [hex, hex', dite_false]

/-- On `ℂ` (`2m = n = 2`), conformal and holomorphic barycenters of finite tuples in the unit disc
coincide identically. -/
theorem finiteConformalBarycenter_complex_eq_finiteHolomorphicBarycenter
    {ι : Type*} [Fintype ι] {z : ι → ℂ} (hz : ∀ i, z i ∈ ball (0 : ℂ) 1) :
    finiteConformalBarycenter z = finiteHolomorphicBarycenter z := by
  classical
  rw [finiteConformalBarycenter_def, finiteHolomorphicBarycenter_def]
  have hex_iff :
      (∃! c ∈ ball (0 : ℂ) 1, ∑ i : ι, poincareReflection c (z i) = 0) ↔
        (∃! c ∈ ball (0 : ℂ) 1, ∑ i : ι, Complex.ballAutomorphism c (z i) = 0) := by
    refine ⟨fun ⟨c, ⟨hc, h1⟩, hu⟩ ↦ ⟨c, ⟨hc, ?_⟩, fun b ⟨hb, h2⟩ ↦ hu b ⟨hb, ?_⟩⟩,
      fun ⟨c, ⟨hc, h1⟩, hu⟩ ↦ ⟨c, ⟨hc, ?_⟩, fun b ⟨hb, h2⟩ ↦ hu b ⟨hb, ?_⟩⟩⟩
    · simpa only [fun i ↦ poincareReflection_complex_eq_ballAutomorphism
        (mem_ball_zero_iff.mp hc) (mem_ball_zero_iff.mp (hz i))] using h1
    · simpa only [fun i ↦ poincareReflection_complex_eq_ballAutomorphism
        (mem_ball_zero_iff.mp hb) (mem_ball_zero_iff.mp (hz i))] using h2
    · simpa only [fun i ↦ poincareReflection_complex_eq_ballAutomorphism
        (mem_ball_zero_iff.mp hc) (mem_ball_zero_iff.mp (hz i))] using h1
    · simpa only [fun i ↦ poincareReflection_complex_eq_ballAutomorphism
        (mem_ball_zero_iff.mp hb) (mem_ball_zero_iff.mp (hz i))] using h2
  by_cases hex : ∃! c ∈ ball (0 : ℂ) 1, ∑ i : ι, poincareReflection c (z i) = 0
  · have hex' := hex_iff.mp hex
    simp only [hex, hex', dite_eq_left]
    refine (hex.choose_spec.2 hex'.choose ⟨hex'.choose_spec.1.1, ?_⟩).symm
    have hc' := hex'.choose_spec.1.1
    simpa only [fun i ↦ poincareReflection_complex_eq_ballAutomorphism
      (mem_ball_zero_iff.mp hc') (mem_ball_zero_iff.mp (hz i))] using hex'.choose_spec.1.2
  · have hex' : ¬ ∃! c ∈ ball (0 : ℂ) 1, ∑ i : ι, Complex.ballAutomorphism c (z i) = 0 :=
      fun h ↦ hex (hex_iff.mpr h)
    simp only [hex, hex', dite_false]

end CoincidenceComplex

/-! ### Part (2): Separation of Barycenters, Automorphisms, and Metrics in `ℂ²` -/

section SeparationHigherDim

/-- In complex dimension `m = 2` (`E = EuclideanSpace ℂ (Fin 2)`), conformal and holomorphic
barycenters differ: for `z₀ = (1/2, 0)` and `z₁ = (0, 1/2)`, the holomorphic barycenter is
`(1/4, 1/4)`, whereas `finiteConformalBarycenter z ≠ finiteHolomorphicBarycenter z`. -/
theorem finiteConformalBarycenter_ne_finiteHolomorphicBarycenter_two_point :
    let E := EuclideanSpace ℂ (Fin 2)
    let z : Fin 2 → E := ![WithLp.toLp 2 ![1 / 2, 0], WithLp.toLp 2 ![0, 1 / 2]]
    finiteHolomorphicBarycenter z = WithLp.toLp 2 ![(1 / 4 : ℂ), 1 / 4] ∧
      finiteConformalBarycenter z ≠ finiteHolomorphicBarycenter z := by
  intro E z
  let a : E := WithLp.toLp 2 ![(1 / 4 : ℂ), 1 / 4]
  have ha_norm_sq : ‖a‖ ^ 2 = 1 / 8 := by
    rw [EuclideanSpace.norm_sq_eq]
    dsimp only [a]
    simp [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num
  have ha_mem : a ∈ ball (0 : E) 1 := by
    rw [mem_ball_zero_iff]
    nlinarith [norm_nonneg a]
  have hz_mem : ∀ i : Fin 2, z i ∈ ball (0 : E) 1 := by
    intro i
    fin_cases i <;>
    · rw [mem_ball_zero_iff, EuclideanSpace.norm_eq]
      dsimp only [z]
      simp [Fin.sum_univ_two]
      norm_num
  have hinner_a_z0 : ⟪a, z 0⟫_ℂ = 1 / 8 := by
    change ∑ i : Fin 2, ⟪a.ofLp i, (z 0).ofLp i⟫_ℂ = 1 / 8
    dsimp only [a, z]
    apply Complex.ext
    · simp [Fin.sum_univ_two]; norm_num
    · simp [Fin.sum_univ_two]
  have hinner_a_z1 : ⟪a, z 1⟫_ℂ = 1 / 8 := by
    change ∑ i : Fin 2, ⟪a.ofLp i, (z 1).ofLp i⟫_ℂ = 1 / 8
    dsimp only [a, z]
    apply Complex.ext
    · simp [Fin.sum_univ_two]; norm_num
    · simp [Fin.sum_univ_two]
  have hproj_sum : Complex.ballProjCLM a (z 0) + Complex.ballProjCLM a (z 1) = (2 : ℂ) • a := by
    rw [Complex.ballProjCLM_apply, Complex.ballProjCLM_apply, ← add_smul, ← mul_add,
      hinner_a_z0, hinner_a_z1, ha_norm_sq]
    push_cast
    congr 1
    norm_num
  have h_hol_sum : ∑ i : Fin 2, Complex.ballAutomorphism a (z i) = 0 := by
    rw [Fin.sum_univ_two, Complex.ballAutomorphism_def, Complex.ballAutomorphism_def,
      hinner_a_z0, hinner_a_z1, ← smul_add]
    have hnum : (a - Complex.ballProjCLM a (z 0) -
        ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ) • (z 0 - Complex.ballProjCLM a (z 0))) +
        (a - Complex.ballProjCLM a (z 1) -
          ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ) • (z 1 - Complex.ballProjCLM a (z 1))) = 0 := by
      have hsub_sum :
          (z 0 - Complex.ballProjCLM a (z 0)) + (z 1 - Complex.ballProjCLM a (z 1)) = 0 := by
        have hz01 : z 0 + z 1 = (2 : ℂ) • a := by
          ext i
          rw [WithLp.ofLp_add, WithLp.ofLp_smul]
          dsimp only [a, z]
          fin_cases i <;> simp <;> norm_num
        calc (z 0 - Complex.ballProjCLM a (z 0)) + (z 1 - Complex.ballProjCLM a (z 1))
            = (z 0 + z 1) - (Complex.ballProjCLM a (z 0) + Complex.ballProjCLM a (z 1)) := by
                module
          _ = 0 := by rw [hz01, hproj_sum, sub_self]
      calc (a - Complex.ballProjCLM a (z 0) -
            ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ) • (z 0 - Complex.ballProjCLM a (z 0))) +
            (a - Complex.ballProjCLM a (z 1) -
              ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ) • (z 1 - Complex.ballProjCLM a (z 1)))
          = ((2 : ℂ) • a - (Complex.ballProjCLM a (z 0) + Complex.ballProjCLM a (z 1))) -
              ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ) •
                ((z 0 - Complex.ballProjCLM a (z 0)) + (z 1 - Complex.ballProjCLM a (z 1))) := by
              module
        _ = 0 := by rw [hproj_sum, hsub_sum, sub_self, smul_zero, sub_zero]
    rw [hnum, smul_zero]
  have ha_eq_hol : finiteHolomorphicBarycenter z = a :=
    (eq_finiteHolomorphicBarycenter_of_sum_eq_zero hz_mem ha_mem h_hol_sum).symm
  refine ⟨ha_eq_hol, fun h_eq ↦ ?_⟩
  have h_conf_sum : ∑ i : Fin 2, poincareReflection a (z i) = 0 := by
    rw [← ha_eq_hol, ← h_eq]
    exact sum_poincareReflection_finiteConformalBarycenter hz_mem
  have hnorm_z0_a : ‖z 0 - a‖ ^ 2 = 1 / 8 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [WithLp.ofLp_sub]
    dsimp only [a, z]
    simp
    norm_num
  have hnorm_z1_a : ‖z 1 - a‖ ^ 2 = 1 / 8 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [WithLp.ofLp_sub]
    dsimp only [a, z]
    simp
    norm_num
  have hnorm_z0 : ‖z 0‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    dsimp only [z]
    simp [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num
  have hnorm_z1 : ‖z 1‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    dsimp only [z]
    simp [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num
  have hden0 : poincareDenom (z 0) a = 25 / 32 := by
    rw [poincareDenom_def, hnorm_z0_a, ha_norm_sq, hnorm_z0]
    norm_num
  have hden1 : poincareDenom (z 1) a = 25 / 32 := by
    rw [poincareDenom_def, hnorm_z1_a, ha_norm_sq, hnorm_z1]
    norm_num
  have hcoord0 := congrArg (fun v : E ↦ (v.ofLp 0).re) h_conf_sum
  rw [Fin.sum_univ_two, poincareReflection_def, poincareReflection_def,
    hden0, hden1, hnorm_z0_a, hnorm_z1_a, ha_norm_sq] at hcoord0
  repeat first
    | rw [WithLp.ofLp_add] at hcoord0
    | rw [WithLp.ofLp_smul] at hcoord0
    | rw [WithLp.ofLp_sub] at hcoord0
  rw [WithLp.ofLp_zero] at hcoord0
  dsimp only [a, z] at hcoord0
  simp at hcoord0
  norm_num at hcoord0

/-- In complex dimension `m = 2`, the Möbius reflection `poincareReflection a` and the holomorphic
ball automorphism `Complex.ballAutomorphism a` are distinct mappings on the unit ball: at
`a = (1/2, 0)` and `z = (0, 1/2)`, their first coordinates are `10/17` and `1/2`, respectively. -/
theorem poincareReflection_ne_ballAutomorphism_fin_two :
    let E := EuclideanSpace ℂ (Fin 2)
    let a : E := WithLp.toLp 2 ![(1 / 2 : ℂ), 0]
    let z : E := WithLp.toLp 2 ![0, (1 / 2 : ℂ)]
    a ∈ ball (0 : E) 1 ∧ z ∈ ball (0 : E) 1 ∧
      poincareReflection a z ≠ Complex.ballAutomorphism a z := by
  intro E a z
  have ha_sq : ‖a‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    dsimp only [a]
    simp [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num
  have hz_sq : ‖z‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    dsimp only [z]
    simp [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num
  have ha_mem : a ∈ ball (0 : E) 1 := by
    rw [mem_ball_zero_iff]
    nlinarith [norm_nonneg a]
  have hz_mem : z ∈ ball (0 : E) 1 := by
    rw [mem_ball_zero_iff]
    nlinarith [norm_nonneg z]
  refine ⟨ha_mem, hz_mem, fun h_eq ↦ ?_⟩
  have hza_sq : ‖z - a‖ ^ 2 = 1 / 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [WithLp.ofLp_sub]
    dsimp only [a, z]
    simp
    norm_num
  have hden : poincareDenom z a = 17 / 16 := by
    rw [poincareDenom_def, hza_sq, hz_sq, ha_sq]
    norm_num
  have hinner : ⟪a, z⟫_ℂ = 0 := by
    change ∑ i : Fin 2, ⟪a.ofLp i, z.ofLp i⟫_ℂ = 0
    dsimp only [a, z]
    simp [Fin.sum_univ_two]
  have hproj : Complex.ballProjCLM a z = 0 := by
    rw [Complex.ballProjCLM_apply, hinner, mul_zero, zero_smul]
  have hcoord0 := congrArg (fun v : E ↦ (v.ofLp 0).re) h_eq
  rw [poincareReflection_def, Complex.ballAutomorphism_def, hden, hza_sq, ha_sq, hinner,
    hproj] at hcoord0
  repeat first
    | rw [WithLp.ofLp_add] at hcoord0
    | rw [WithLp.ofLp_smul] at hcoord0
    | rw [WithLp.ofLp_sub] at hcoord0
  dsimp only [a, z] at hcoord0
  simp at hcoord0
  norm_num at hcoord0

private lemma lt_of_cosh_lt_cosh_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : Real.cosh x < Real.cosh y) : x < y := by
  by_contra hle
  push Not at hle
  have h1 : Real.exp y ≤ Real.exp x := Real.exp_le_exp.mpr hle
  have h2 : Real.exp (-(x + y)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he1 : Real.exp (-(x + y)) * Real.exp y = Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-(x + y)) * Real.exp x = Real.exp (-y) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [Real.cosh_eq, Real.cosh_eq] at h
  nlinarith

/-- In complex dimension `m = 2`, the Poincaré hyperbolic metric `poincareDist` and the Bergman
metric `bergmanDist` are not bi-Lipschitz equivalent: the ratio `poincareDist z w / bergmanDist z w`
is unbounded on the open unit ball (along complex-tangential displacements near the boundary). -/
theorem poincareDist_not_bilipschitz_bergmanDist :
    ∀ C : ℝ, ∃ z w : EuclideanSpace ℂ (Fin 2),
      z ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) 1 ∧
      w ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) 1 ∧
      C * bergmanDist z w < poincareDist z w := by
  intro C
  set E := EuclideanSpace ℂ (Fin 2)
  set M : ℝ := max C 1
  have hM_ge_one : 1 ≤ M := le_max_right C 1
  have hC_le_M : C ≤ M := le_max_left C 1
  have hcoshM_ge : 1 ≤ Real.cosh M := Real.one_le_cosh M
  set t : ℝ := (3 * Real.cosh M ^ 2)⁻¹
  have ht_pos : 0 < t := by positivity
  have h3cosh_ge : 3 ≤ 3 * Real.cosh M ^ 2 := by nlinarith
  have ht_lt_one : t < 1 := by
    rw [inv_lt_one_iff₀]
    right
    linarith
  have h1mt_pos : 0 < 1 - t := by linarith
  set r : ℝ := Real.sqrt (1 - t)
  have hr_sq : r ^ 2 = 1 - t := Real.sq_sqrt h1mt_pos.le
  set s : ℝ := Real.sqrt t / 2
  have hs_sq : s ^ 2 = t / 4 := by
    dsimp only [s]
    rw [div_pow, Real.sq_sqrt ht_pos.le]
    ring
  let z : E := WithLp.toLp 2 ![(r : ℂ), 0]
  let w : E := WithLp.toLp 2 ![(r : ℂ), (s : ℂ)]
  have hz_sq : ‖z‖ ^ 2 = 1 - t := by
    rw [EuclideanSpace.norm_sq_eq]
    dsimp only [z]
    simp [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, hr_sq]
  have hw_sq : ‖w‖ ^ 2 = 1 - 3 * t / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    dsimp only [w]
    simp only [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_re, Complex.ofReal_im,
      ← sq, hr_sq, hs_sq]
    ring
  have hz_lt : ‖z‖ < 1 := by nlinarith [norm_nonneg z]
  have hw_lt : ‖w‖ < 1 := by nlinarith [norm_nonneg w]
  have hz_mem : z ∈ ball (0 : E) 1 := mem_ball_zero_iff.mpr hz_lt
  have hw_mem : w ∈ ball (0 : E) 1 := mem_ball_zero_iff.mpr hw_lt
  have hinner : ⟪w, z⟫_ℂ = ((1 - t : ℝ) : ℂ) := by
    change ∑ i : Fin 2, ⟪w.ofLp i, z.ofLp i⟫_ℂ = ((1 - t : ℝ) : ℂ)
    dsimp only [z, w]
    apply Complex.ext
    · simp [Fin.sum_univ_two, ← sq, ← Complex.ofReal_pow, hr_sq]
    · simp [Fin.sum_univ_two]
  have h1sub_inner_sq : ‖1 - ⟪w, z⟫_ℂ‖ ^ 2 = t ^ 2 := by
    rw [hinner, show (1 : ℂ) - ((1 - t : ℝ) : ℂ) = (t : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
  have hcosh_bergman : Real.cosh (bergmanDist z w) ^ 2 = 4 / 3 := by
    rw [cosh_sq_bergmanDist hz_lt hw_lt, h1sub_inner_sq, hz_sq, hw_sq]
    field_simp [ht_pos.ne']
    ring
  have hbergman_lt_one : bergmanDist z w < 1 := by
    have hexp1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have hcosh1_gt : (5 / 4 : ℝ) < Real.cosh 1 := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-1 : ℝ)]
    have hcosh_lt : Real.cosh (bergmanDist z w) < Real.cosh 1 := by
      nlinarith [Real.cosh_pos (bergmanDist z w), Real.cosh_pos 1]
    exact lt_of_cosh_lt_cosh_of_nonneg (bergmanDist_nonneg hz_lt hw_lt) zero_le_one hcosh_lt
  have hzw_sq : ‖z - w‖ ^ 2 = t / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [WithLp.ofLp_sub]
    dsimp only [z, w]
    simp [← sq, hs_sq]
  have hcosh_poincare : Real.cosh (poincareDist z w) ^ 2 = Real.cosh M ^ 2 + 1 := by
    rw [cosh_sq_poincareDist hz_lt hw_lt, poincareDenom_def, hzw_sq, hz_sq, hw_sq]
    have h3t : 3 * t = (Real.cosh M ^ 2)⁻¹ := by
      dsimp only [t]
      rw [mul_inv, mul_inv_cancel_left₀ (by norm_num : (3 : ℝ) ≠ 0)]
    have h1 : (t / 4 + (1 - (1 - 3 * t / 4)) * (1 - (1 - t))) /
        ((1 - (1 - t)) * (1 - (1 - 3 * t / 4))) = (3 * t)⁻¹ + 1 := by
      field_simp [ht_pos.ne']
      ring
    rw [h1, h3t, inv_inv]
  have hM_lt_poincare : M < poincareDist z w := by
    have hcosh_lt : Real.cosh M < Real.cosh (poincareDist z w) := by
      nlinarith [Real.cosh_pos M, Real.cosh_pos (poincareDist z w)]
    exact lt_of_cosh_lt_cosh_of_nonneg (by linarith) (poincareDist_nonneg hz_lt hw_lt) hcosh_lt
  refine ⟨z, w, hz_mem, hw_mem, ?_⟩
  have hbergman_nonneg : 0 ≤ bergmanDist z w := bergmanDist_nonneg hz_lt hw_lt
  nlinarith

end SeparationHigherDim

/-! ### Part (3): Evenness of Real Dimension for Complex Inner Product Spaces -/

section OddRealDimension

/-- Any nontrivial finite-dimensional complex inner product space has positive even real dimension,
so odd-dimensional real Euclidean balls `ℝ^{2k+1}` admit no compatible complex inner product
structure (and therefore only conformal, not holomorphic, barycenters). -/
theorem even_finrank_real_of_innerProductSpace_complex
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Nontrivial E] :
    0 < Module.finrank ℝ E ∧ Even (Module.finrank ℝ E) := by
  have _ : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) (A := ℂ) (M := E)
  refine ⟨Module.finrank_pos, Module.finrank ℂ E, ?_⟩
  have h2 : Module.finrank ℝ ℂ = 2 := by
    rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]
  rw [← Module.finrank_mul_finrank ℝ ℂ E, h2, two_mul]

end OddRealDimension

/-! ### Part (4): Symmetry at the Origin -/

section SymmetryAtZero

private lemma eq_zero_of_eq_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (hv : v = -v) : v = 0 := by
  have h2 : (2 : ℝ) • v = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hv
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- If a `poincareMeasure`-null-measurable subset `D ⊆ ball (0 : E) 1` of finite positive
Poincaré measure is symmetric with respect to the origin (`∀ x ∈ D, -x ∈ D`), then
`conformalBarycenter E D = 0`. -/
theorem conformalBarycenter_eq_zero_of_neg_mem
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {D : Set E} (hD_meas : NullMeasurableSet D (poincareMeasure E)) (hD_sub : D ⊆ ball (0 : E) 1)
    (hD_pos : 0 < poincareMeasure E D) (hD_fin : poincareMeasure E D < ⊤)
    (hD_symm : ∀ x ∈ D, -x ∈ D) :
    conformalBarycenter E D = 0 := by
  have h_img_eq : poincareMoebius (LinearIsometryEquiv.refl ℝ E) 0 '' D = D := by
    ext y
    simp only [mem_image, poincareMoebius_def, poincareReflection_zero_left,
      LinearIsometryEquiv.coe_refl, id_eq]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hD_symm x hx, fun hy ↦ ⟨-y, hD_symm y hy, neg_neg y⟩⟩
  have h0 : ∀ x : E, poincareMoebius (LinearIsometryEquiv.refl ℝ E) 0 x = -x := fun x ↦ by
    simp [poincareMoebius_def]
  have hint : ∫ y in D, poincareReflection 0 y ∂poincareMeasure E = 0 := by
    have h1 := integral_image_poincareMoebius_poincareMeasure_nullMeasurable
      (LinearIsometryEquiv.refl ℝ E) (mem_ball_self zero_lt_one) hD_meas hD_sub (fun y ↦ y)
    rw [h_img_eq] at h1
    simp_rw [h0] at h1
    rw [integral_neg] at h1
    have hzero : ∫ x in D, x ∂poincareMeasure E = 0 := eq_zero_of_eq_neg h1
    simp_rw [poincareReflection_zero_left]
    rw [integral_neg, hzero, neg_zero]
  exact (eq_conformalBarycenter_of_integral_eq_zero
    hD_meas hD_sub hD_pos hD_fin (mem_ball_self zero_lt_one) hint).symm

/-- If a `bergmanMeasure`-null-measurable subset `K ⊆ ball (0 : E) 1` of finite positive
Bergman measure is symmetric with respect to the origin (`∀ z ∈ K, -z ∈ K`), then
`holomorphicBarycenter E K = 0`. -/
theorem holomorphicBarycenter_eq_zero_of_neg_mem
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {K : Set E} (hK_meas : NullMeasurableSet K (bergmanMeasure E)) (hK_sub : K ⊆ ball (0 : E) 1)
    (hK_pos : 0 < bergmanMeasure E K) (hK_fin : bergmanMeasure E K < ⊤)
    (hK_symm : ∀ z ∈ K, -z ∈ K) :
    holomorphicBarycenter E K = 0 := by
  have _ : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) (A := ℂ) (M := E)
  have h0 : ∀ z : E, Complex.ballAutomorphism 0 z = -z := fun z ↦ by
    rw [Complex.ballAutomorphism_def, Complex.ballProjCLM_zero]
    simp
  have h_img_eq : bergmanAut (LinearIsometryEquiv.refl ℂ E) 0 '' K = K := by
    ext w
    simp only [mem_image, bergmanAut_def, h0, LinearIsometryEquiv.coe_refl, id_eq]
    exact ⟨fun ⟨z, hz, hzw⟩ ↦ hzw ▸ hK_symm z hz, fun hw ↦ ⟨-w, hK_symm w hw, neg_neg w⟩⟩
  have h0_aut : ∀ z : E, bergmanAut (LinearIsometryEquiv.refl ℂ E) 0 z = -z := fun z ↦ by
    simp [bergmanAut_def, h0]
  have hint : ∫ w in K, Complex.ballAutomorphism 0 w ∂bergmanMeasure E = 0 := by
    have h1 := integral_image_bergmanAut_bergmanMeasure_nullMeasurable
      (LinearIsometryEquiv.refl ℂ E) (mem_ball_self zero_lt_one) hK_meas hK_sub (fun w ↦ w)
    rw [h_img_eq] at h1
    simp_rw [h0_aut] at h1
    rw [integral_neg] at h1
    have hzero : ∫ z in K, z ∂bergmanMeasure E = 0 := eq_zero_of_eq_neg h1
    simp_rw [h0]
    rw [integral_neg, hzero, neg_zero]
  exact (eq_holomorphicBarycenter_of_integral_eq_zero
    hK_meas hK_sub hK_pos hK_fin (mem_ball_self zero_lt_one) hint).symm

/-- If a `volume`-null-measurable subset `D ⊆ ball (0 : E) 1` of finite positive Lebesgue measure
is symmetric with respect to the origin (`∀ x ∈ D, -x ∈ D`), then its Lebesgue-measure Poincaré
barycenter equals `0`. -/
theorem poincareMeasureBarycenter_volume_eq_zero_of_neg_mem
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {D : Set E} (hD_meas : NullMeasurableSet D volume) (hD_sub : D ⊆ ball (0 : E) 1)
    (hD_pos : 0 < volume D) (hD_fin : volume D < ⊤)
    (hD_symm : ∀ x ∈ D, -x ∈ D) :
    poincareMeasureBarycenter volume D = 0 := by
  have hmp_neg : MeasurePreserving (Neg.neg : E → E) volume volume := by
    refine ⟨measurable_neg, ?_⟩
    ext s hs
    rw [Measure.map_apply measurable_neg hs]
    have hpre := Measure.addHaar_preimage_linearEquiv (volume : Measure E) (LinearEquiv.neg ℝ) s
    have hdet : |LinearMap.det ((LinearEquiv.neg ℝ : E ≃ₗ[ℝ] E).symm : E →ₗ[ℝ] E)| = 1 := by
      have hsymm : ((LinearEquiv.neg ℝ : E ≃ₗ[ℝ] E).symm : E →ₗ[ℝ] E) =
        (-1 : ℝ) • LinearMap.id := by
        ext x; simp
      rw [hsymm, LinearMap.det_smul, LinearMap.det_id, mul_one, abs_pow, abs_neg, abs_one, one_pow]
    rw [hdet, ENNReal.ofReal_one, one_mul] at hpre
    exact hpre
  have h_preimage : (Neg.neg : E → E) ⁻¹' D = D := by
    ext x
    exact ⟨fun hx ↦ neg_neg x ▸ hD_symm (-x) hx, fun hx ↦ hD_symm x hx⟩
  have h1 : ∫ x in D, (-x) ∂volume = ∫ y in D, y ∂volume := by
    have hmp := hmp_neg.setIntegral_preimage_emb
      (MeasurableEquiv.neg E).measurableEmbedding (fun y : E ↦ y) D
    change ∫ x in (Neg.neg : E → E) ⁻¹' D, (-x) ∂volume = ∫ y in D, y ∂volume at hmp
    rwa [h_preimage] at hmp
  have hzero : ∫ y in D, y ∂volume = 0 := by
    rw [integral_neg] at h1
    exact eq_zero_of_eq_neg h1.symm
  have hint : ∫ y in D, poincareReflection 0 y ∂volume = 0 := by
    simp_rw [poincareReflection_zero_left]
    rw [integral_neg, hzero, neg_zero]
  exact (eq_poincareMeasureBarycenter_of_integral_eq_zero
    hD_meas hD_sub hD_pos hD_fin (mem_ball_self zero_lt_one) hint).symm

end SymmetryAtZero

end Papers.arxiv_2410_02257
