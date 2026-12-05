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

public import Papers.arxiv_2412_09629.Discrepancy
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hilbert-Space Rademacher Symmetrization and Empirical Kernel Mean Embeddings

Develops the Rademacher symmetrization machinery used in Lemma 2 (Appendix A, Eq. (610),
Theorem 29 of Gretton et al. 2012) of Chen et al., *Online Adaptive Real-Time Beamforming Design
for Dynamic Environments in Cell-Free Systems* (`arXiv:2412.09629v1`):

1. Hilbert-space Rademacher norm inequality `expect_norm_rademacher_sum_le`:
   `𝔼_{ε ∈ {±1}^ι}[‖∑_i ε_i v_i‖] ≤ √(∑_i ‖v_i‖^2)`.
2. Explicit kernel norm expansions (`norm_kernelMeanEmbedding_sub_empirical_eq` and
   `norm_mixture_empirical_sub_eq`) expressing empirical Kolmogorov-space distances in measurable
   kernel coordinates.
3. Rademacher symmetrization bound `integral_norm_kernelMeanEmbedding_sub_empirical_le`:
   `𝔼_{x ∼ ν^D}[‖m_k(ν) - \hat{m}_k(x)‖] ≤ (2 / D) 𝔼_{x ∼ ν^D}[√(∑_{d=1}^D k(x_d, x_d))]`.

## Main declarations

* `Papers.arxiv_2412_09629.expect_norm_rademacher_sum_le`: Hilbert-space Rademacher norm
  expectation inequality.
* `Papers.arxiv_2412_09629.norm_kernelMeanEmbedding_sub_empirical_eq`: measurable kernel
  formula for `‖m_k(ν) - \hat{m}_k(x)‖`.
* `Papers.arxiv_2412_09629.norm_mixture_empirical_sub_eq`: measurable kernel formula for
  `‖∑_t κ_t \hat{m}_k(u^{(t)}) - \hat{m}_k(v)‖`.
* `Papers.arxiv_2412_09629.integral_norm_kernelMeanEmbedding_sub_empirical_le`: symmetrization
  bound for empirical kernel mean embeddings.

## Source correspondence

* `Manuscript.tex`: Appendix A, Lemma 2 (Eq. (610)).

## Formalization Notes

None for the symmetrization lemmas formalized in this module.
-/

public section

namespace Papers.arxiv_2412_09629

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace BigOperators

section RademacherHilbert

private lemma finset_expect_sq_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (Finset.expect s f) ^ 2 ≤ Finset.expect s (fun x ↦ (f x) ^ 2) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hcard : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, div_pow, div_le_div_iff₀
      (sq_pos_of_pos hcard) hcard]
    have hcs := sq_sum_le_card_mul_sum_sq (s := s) (f := f)
    calc
      (∑ x ∈ s, f x) ^ 2 * (s.card : ℝ)
          ≤ ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2) * (s.card : ℝ) :=
            mul_le_mul_of_nonneg_right hcs hcard.le
      _ = (∑ x ∈ s, (f x) ^ 2) * (s.card : ℝ) ^ 2 := by ring

private lemma rademacher_unit_sq (u : ℤˣ) : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

private lemma expect_rademacher_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) (r : ℝ) :
    (𝔼 ε : ι → ℤˣ, ((ε i : ℤ) : ℝ) * (((ε j : ℤ) : ℝ) * r)) =
      if i = j then r else 0 := by
  by_cases hij : i = j
  · subst hij
    simp_rw [← mul_assoc, rademacher_unit_sq, one_mul]
    simp
  · let flip : (ι → ℤˣ) ≃ (ι → ℤˣ) :=
      { toFun := fun ε k ↦ if k = i then -ε i else ε k
        invFun := fun ε k ↦ if k = i then -ε i else ε k
        left_inv := fun ε ↦ by
          funext k
          by_cases hk : k = i <;> simp [hk]
        right_inv := fun ε ↦ by
          funext k
          by_cases hk : k = i <;> simp [hk] }
    have hneg :
        (𝔼 ε : ι → ℤˣ, ((ε i : ℤ) : ℝ) * (((ε j : ℤ) : ℝ) * r)) =
          -(𝔼 ε : ι → ℤˣ, ((ε i : ℤ) : ℝ) * (((ε j : ℤ) : ℝ) * r)) := by
      rw [← Finset.expect_neg_distrib]
      refine Fintype.expect_equiv flip _ _ fun ε ↦ ?_
      simp [flip, Ne.symm hij]
    rw [ite_eq_right_iff.mpr]
    swap
    · intro h
      exact absurd h hij
    linarith

/-- Hilbert-space Rademacher norm inequality:
`𝔼_{ε ∈ {±1}^ι} ‖∑ i, ε_i • v_i‖ ≤ √(∑ i, ‖v_i‖^2)`. -/
theorem expect_norm_rademacher_sum_le {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : ι → E) :
    (𝔼 ε : ι → ℤˣ, ‖∑ i : ι, ((ε i : ℤ) : ℝ) • v i‖) ≤
      Real.sqrt (∑ i : ι, ‖v i‖ ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  calc
    (𝔼 ε : ι → ℤˣ, ‖∑ i : ι, ((ε i : ℤ) : ℝ) • v i‖) ^ 2
        ≤ 𝔼 ε : ι → ℤˣ, ‖∑ i : ι, ((ε i : ℤ) : ℝ) • v i‖ ^ 2 :=
          finset_expect_sq_le Finset.univ _
    _ = 𝔼 ε : ι → ℤˣ,
          ∑ i : ι, ∑ j : ι, ((ε i : ℤ) : ℝ) * (((ε j : ℤ) : ℝ) * ⟪v i, v j⟫_ℝ) := by
          refine Finset.expect_congr rfl fun ε _ ↦ ?_
          rw [← real_inner_self_eq_norm_sq, sum_inner]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [real_inner_smul_left, real_inner_smul_right]
    _ = ∑ i : ι, ∑ j : ι,
          𝔼 ε : ι → ℤˣ, ((ε i : ℤ) : ℝ) * (((ε j : ℤ) : ℝ) * ⟪v i, v j⟫_ℝ) := by
          rw [Finset.expect_sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.expect_sum_comm]
    _ = ∑ i : ι, ‖v i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [expect_rademacher_pair, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
            real_inner_self_eq_norm_sq]

end RademacherHilbert

section KernelNormExpansions

variable {X : Type*} {k : X → X → ℝ}

private lemma norm_rademacher_kolmogorovFeature_eq {D : ℕ} (hk : Matrix.PosSemidef k)
    (ε : Fin D → ℤˣ) (xs : Fin D → X) :
    ‖∑ d : Fin D, ((ε d : ℤ) : ℝ) • hk.kolmogorovFeature (xs d)‖ =
      Real.sqrt (∑ d₁ : Fin D, ∑ d₂ : Fin D,
        ((ε d₁ : ℤ) : ℝ) * (((ε d₂ : ℤ) : ℝ) * k (xs d₁) (xs d₂))) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, hk.inner_kolmogorovFeature]

private lemma inner_empiricalMeanEmbedding_eq {D : ℕ} (hk : Matrix.PosSemidef k)
    (xs ys : Fin D → X) :
    ⟪empiricalMeanEmbedding hk xs, empiricalMeanEmbedding hk ys⟫_ℝ =
      (D : ℝ)⁻¹ ^ 2 * ∑ d₁ : Fin D, ∑ d₂ : Fin D, k (xs d₁) (ys d₂) := by
  rw [empiricalMeanEmbedding_def, empiricalMeanEmbedding_def, real_inner_smul_left,
    real_inner_smul_right, sum_inner]
  have hsum :
      (∑ d₁ : Fin D, ⟪hk.kolmogorovFeature (xs d₁),
        ∑ d₂ : Fin D, hk.kolmogorovFeature (ys d₂)⟫_ℝ) =
      ∑ d₁ : Fin D, ∑ d₂ : Fin D, k (xs d₁) (ys d₂) := by
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
    rw [hk.inner_kolmogorovFeature]
  rw [hsum]
  ring

private lemma norm_empiricalMeanEmbedding_sub_eq {D : ℕ} (hk : Matrix.PosSemidef k)
    (xs ys : Fin D → X) :
    ‖empiricalMeanEmbedding hk xs - empiricalMeanEmbedding hk ys‖ =
      Real.sqrt
        ((D : ℝ)⁻¹ ^ 2 * (∑ d₁ : Fin D, ∑ d₂ : Fin D, k (xs d₁) (xs d₂)) -
         2 * ((D : ℝ)⁻¹ ^ 2 * (∑ d₁ : Fin D, ∑ d₂ : Fin D, k (xs d₁) (ys d₂))) +
         (D : ℝ)⁻¹ ^ 2 * (∑ d₁ : Fin D, ∑ d₂ : Fin D, k (ys d₁) (ys d₂))) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_empiricalMeanEmbedding_eq,
    inner_empiricalMeanEmbedding_eq, inner_empiricalMeanEmbedding_eq]

/-- Express the Kolmogorov-space distance `‖m_k(ν) - \hat{m}_k(x)‖` directly in terms of kernel
evaluations and integrals `∫ v, k (x_d) v ∂ν`, enabling measurability proofs without separable
Hilbert-space structure on `hk.KolmogorovSpace`. -/
theorem norm_kernelMeanEmbedding_sub_empirical_eq [MeasurableSpace X]
    (hk : Matrix.PosSemidef k) {ν : Measure X} (hν : Integrable hk.kolmogorovFeature ν)
    {D : ℕ} (xs : Fin D → X) :
    ‖hk.kernelMeanEmbedding ν - empiricalMeanEmbedding hk xs‖ =
      Real.sqrt
        (‖hk.kernelMeanEmbedding ν‖ ^ 2 -
         2 * ((D : ℝ)⁻¹ * ∑ d : Fin D, ∫ v, k (xs d) v ∂ν) +
         (D : ℝ)⁻¹ ^ 2 * (∑ d₁ : Fin D, ∑ d₂ : Fin D, k (xs d₁) (xs d₂))) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, ← real_inner_self_eq_norm_sq]
  have hnorm_emp : ‖empiricalMeanEmbedding hk xs‖ ^ 2 =
      (D : ℝ)⁻¹ ^ 2 * (∑ d₁ : Fin D, ∑ d₂ : Fin D, k (xs d₁) (xs d₂)) := by
    rw [← real_inner_self_eq_norm_sq, inner_empiricalMeanEmbedding_eq]
  have hnorm_mean : ⟪hk.kernelMeanEmbedding ν, hk.kernelMeanEmbedding ν⟫_ℝ =
      ‖hk.kernelMeanEmbedding ν‖ ^ 2 :=
    real_inner_self_eq_norm_sq _
  have hcross : ⟪hk.kernelMeanEmbedding ν, empiricalMeanEmbedding hk xs⟫_ℝ =
      (D : ℝ)⁻¹ * ∑ d : Fin D, ∫ v, k (xs d) v ∂ν := by
    rw [empiricalMeanEmbedding_def, real_inner_smul_right, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [real_inner_comm, hk.kernelMeanEmbedding_def, ← integral_inner hν]
    refine integral_congr_ae (ae_of_all ν fun v ↦ ?_)
    exact hk.inner_kolmogorovFeature (xs d) v
  rw [hnorm_emp, hnorm_mean, hcross]

/-- Express the Kolmogorov-space distance between a `κ`-weighted empirical mixture embedding and
a target empirical embedding directly in terms of pairwise kernel evaluations. -/
theorem norm_mixture_empirical_sub_eq {T D : ℕ} (hk : Matrix.PosSemidef k)
    (κ : Fin T → ℝ) (us : Fin T → Fin D → X) (vs : Fin D → X) :
    ‖(∑ t : Fin T, κ t • empiricalMeanEmbedding hk (us t)) - empiricalMeanEmbedding hk vs‖ =
      Real.sqrt
        ((∑ t₁ : Fin T, ∑ t₂ : Fin T,
            κ t₁ * κ t₂ * ((D : ℝ)⁻¹ ^ 2 * ∑ d₁ : Fin D, ∑ d₂ : Fin D, k (us t₁ d₁) (us t₂ d₂))) -
         2 * (∑ t : Fin T,
            κ t * ((D : ℝ)⁻¹ ^ 2 * ∑ d₁ : Fin D, ∑ d₂ : Fin D, k (us t d₁) (vs d₂))) +
         (D : ℝ)⁻¹ ^ 2 * (∑ d₁ : Fin D, ∑ d₂ : Fin D, k (vs d₁) (vs d₂))) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_empiricalMeanEmbedding_eq]
  have h1 :
      ⟪∑ t : Fin T, κ t • empiricalMeanEmbedding hk (us t),
        ∑ t : Fin T, κ t • empiricalMeanEmbedding hk (us t)⟫_ℝ =
      ∑ t₁ : Fin T, ∑ t₂ : Fin T,
        κ t₁ * κ t₂ * ((D : ℝ)⁻¹ ^ 2 * ∑ d₁ : Fin D, ∑ d₂ : Fin D, k (us t₁ d₁) (us t₂ d₂)) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, inner_empiricalMeanEmbedding_eq]
    ring
  have h2 :
      ⟪∑ t : Fin T, κ t • empiricalMeanEmbedding hk (us t), empiricalMeanEmbedding hk vs⟫_ℝ =
      ∑ t : Fin T, κ t * ((D : ℝ)⁻¹ ^ 2 * ∑ d₁ : Fin D, ∑ d₂ : Fin D, k (us t d₁) (vs d₂)) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [real_inner_smul_left, inner_empiricalMeanEmbedding_eq]
  rw [h1, h2]

end KernelNormExpansions

section SymmetrizationKernel

variable {X : Type*} [MeasurableSpace X] {k : X → X → ℝ}

private lemma integral_empiricalMeanEmbedding_pi (hk : Matrix.PosSemidef k)
    {ν : Measure X} [IsProbabilityMeasure ν] (hν : Integrable hk.kolmogorovFeature ν)
    {D : ℕ} (hD : 0 < D) :
    ∫ xs : Fin D → X, empiricalMeanEmbedding hk xs ∂(Measure.pi fun _ : Fin D ↦ ν) =
      hk.kernelMeanEmbedding ν := by
  let πν : Measure (Fin D → X) := Measure.pi fun _ : Fin D ↦ ν
  have hint_coord : ∀ d : Fin D, Integrable (fun xs : Fin D → X ↦ hk.kolmogorovFeature (xs d)) πν :=
    fun d ↦ (measurePreserving_eval (fun _ : Fin D ↦ ν) d).integrable_comp_of_integrable hν
  have heq : (fun xs : Fin D → X ↦ empiricalMeanEmbedding hk xs) =
      fun xs ↦ (D : ℝ)⁻¹ • ∑ d : Fin D, hk.kolmogorovFeature (xs d) := by
    funext xs
    exact empiricalMeanEmbedding_def hk xs
  rw [heq, integral_smul, integral_finsetSum Finset.univ (fun d _ ↦ hint_coord d)]
  have hsum : (∑ d : Fin D, ∫ xs : Fin D → X, hk.kolmogorovFeature (xs d) ∂πν) =
      (D : ℝ) • hk.kernelMeanEmbedding ν := by
    have heach : ∀ d : Fin D,
        ∫ xs : Fin D → X, hk.kolmogorovFeature (xs d) ∂πν = hk.kernelMeanEmbedding ν := fun d ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin D ↦ ν) d
      have hmap : Measure.map (Function.eval d) πν = ν := hmp.map_eq
      have hint_eq : ∫ xs : Fin D → X, hk.kolmogorovFeature (Function.eval d xs) ∂πν =
          ∫ x : X, hk.kolmogorovFeature x ∂(Measure.map (Function.eval d) πν) :=
        (integral_map (measurable_pi_apply d).aemeasurable
          (hmap ▸ hν.aestronglyMeasurable)).symm
      simpa only [hmap, ← hk.kernelMeanEmbedding_def ν] using hint_eq
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    exact (Nat.cast_smul_eq_nsmul ℝ D _).symm
  rw [hsum, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hD.ne'), one_smul]

private def coordSwapPair {X : Type*} {D : ℕ} (ε : Fin D → ℤˣ)
    (p : (Fin D → X) × (Fin D → X)) : (Fin D → X) × (Fin D → X) :=
  (fun d ↦ if ε d = 1 then p.1 d else p.2 d,
   fun d ↦ if ε d = 1 then p.2 d else p.1 d)

private lemma measurePreserving_coordSwapPair
    (ν : Measure X) [IsProbabilityMeasure ν] {D : ℕ} (ε : Fin D → ℤˣ) :
    MeasurePreserving (coordSwapPair ε)
      ((Measure.pi fun _ : Fin D ↦ ν).prod (Measure.pi fun _ : Fin D ↦ ν))
      ((Measure.pi fun _ : Fin D ↦ ν).prod (Measure.pi fun _ : Fin D ↦ ν)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow X X (Fin D)
  let f (d : Fin D) : X × X → X × X := if ε d = 1 then id else Prod.swap
  have mp_f : ∀ d : Fin D, MeasurePreserving (f d) (ν.prod ν) (ν.prod ν) := fun d ↦ by
    by_cases h : ε d = 1 <;> simp [f, h, MeasurePreserving.id, Measure.measurePreserving_swap]
  have mp2 := measurePreserving_arrowProdEquivProdArrow X X (Fin D) (fun _ ↦ ν) (fun _ ↦ ν)
  have hcomp : e1 ∘ (fun (z : Fin D → X × X) d ↦ f d (z d)) ∘ e1.symm = coordSwapPair ε := by
    ext p d <;> by_cases h : ε d = 1 <;> simp [e1, f, coordSwapPair, h,
      MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
  rw [← hcomp]
  exact mp2.comp ((measurePreserving_pi _ _ mp_f).comp mp2.symm)

private lemma measurable_coordSwapPair {D : ℕ}
    (ε : Fin D → ℤˣ) :
    Measurable (coordSwapPair (X := X) ε) := by
  refine Measurable.prodMk ?_ ?_
  · refine Measurable.of_eval fun d ↦ ?_
    by_cases h1 : ε d = 1
    · simp only [h1, ↓reduceIte]
      exact (measurable_pi_apply d).comp measurable_fst
    · simp only [h1, ↓reduceIte]
      exact (measurable_pi_apply d).comp measurable_snd
  · refine Measurable.of_eval fun d ↦ ?_
    by_cases h1 : ε d = 1
    · simp only [h1, ↓reduceIte]
      exact (measurable_pi_apply d).comp measurable_snd
    · simp only [h1, ↓reduceIte]
      exact (measurable_pi_apply d).comp measurable_fst

omit [MeasurableSpace X] in
private lemma empiricalMeanEmbedding_sub_coordSwapPair {D : ℕ} (hk : Matrix.PosSemidef k)
    (ε : Fin D → ℤˣ) (p : (Fin D → X) × (Fin D → X)) :
    empiricalMeanEmbedding hk (coordSwapPair ε p).2 -
      empiricalMeanEmbedding hk (coordSwapPair ε p).1 =
      (D : ℝ)⁻¹ • ∑ d : Fin D,
        ((ε d : ℤ) : ℝ) • (hk.kolmogorovFeature (p.2 d) - hk.kolmogorovFeature (p.1 d)) := by
  rw [empiricalMeanEmbedding_def, empiricalMeanEmbedding_def, ← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rcases Int.units_eq_one_or (ε d) with h1 | h1
  · simp [coordSwapPair, h1]
  · simp [coordSwapPair, h1]

/-- Rademacher symmetrization bound for the empirical kernel mean embedding:
`𝔼_{x ∼ ν^D}[‖m_k(ν) - \hat{m}_k(x)‖] ≤ (2 / D) 𝔼_{x ∼ ν^D}[√(∑_{d=1}^D k(x_d, x_d))]`. -/
theorem integral_norm_kernelMeanEmbedding_sub_empirical_le
    (hk : Matrix.PosSemidef k) (hk_meas : Measurable (Function.uncurry k))
    {K : ℝ} (hk_bdd : ∀ u, k u u ≤ K)
    {ν : Measure X} [IsProbabilityMeasure ν] (hν : Integrable hk.kolmogorovFeature ν)
    {D : ℕ} (hD : 0 < D) :
    ∫ xs : Fin D → X, ‖hk.kernelMeanEmbedding ν - empiricalMeanEmbedding hk xs‖
        ∂(Measure.pi fun _ : Fin D ↦ ν) ≤
      (2 / (D : ℝ)) * ∫ xs : Fin D → X, Real.sqrt (∑ d : Fin D, k (xs d) (xs d))
        ∂(Measure.pi fun _ : Fin D ↦ ν) := by
  let πν : Measure (Fin D → X) := Measure.pi fun _ : Fin D ↦ ν
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hφ_norm : ∀ u, ‖hk.kolmogorovFeature u‖ ≤ Real.sqrt K := fun u ↦
    Real.le_sqrt_of_sq_le (by simpa using hk_bdd u)
  have hemp_norm : ∀ xs : Fin D → X, ‖empiricalMeanEmbedding hk xs‖ ≤ Real.sqrt K := fun xs ↦ by
    rw [empiricalMeanEmbedding_def, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg D))]
    calc
      (D : ℝ)⁻¹ * ‖∑ d : Fin D, hk.kolmogorovFeature (xs d)‖
          ≤ (D : ℝ)⁻¹ * ∑ d : Fin D, ‖hk.kolmogorovFeature (xs d)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg D))
      _ ≤ (D : ℝ)⁻¹ * ∑ _d : Fin D, Real.sqrt K :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ ↦ hφ_norm (xs d))
              (inv_nonneg.mpr (Nat.cast_nonneg D))
      _ = Real.sqrt K := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact inv_mul_cancel_left₀ hDne _
  have hemp_int : Integrable (empiricalMeanEmbedding hk : (Fin D → X) → hk.KolmogorovSpace) πν := by
    have heq : (empiricalMeanEmbedding hk : (Fin D → X) → hk.KolmogorovSpace) =
        fun xs ↦ (D : ℝ)⁻¹ • ∑ d : Fin D, hk.kolmogorovFeature (xs d) := by
      funext xs
      exact empiricalMeanEmbedding_def hk xs
    rw [heq]
    have hsum_int : Integrable (fun xs : Fin D → X ↦ ∑ d : Fin D, hk.kolmogorovFeature (xs d))
        (Measure.pi fun _ : Fin D ↦ ν) :=
      integrable_finsetSum Finset.univ fun d _ ↦
        (measurePreserving_eval (fun _ : Fin D ↦ ν) d).integrable_comp_of_integrable hν
    exact hsum_int.smul ((D : ℝ)⁻¹)
  let diffPair (p : (Fin D → X) × (Fin D → X)) : ℝ :=
    ‖empiricalMeanEmbedding hk p.2 - empiricalMeanEmbedding hk p.1‖
  have hdiff_meas : Measurable diffPair := by
    have heq : diffPair = fun p : (Fin D → X) × (Fin D → X) ↦
        Real.sqrt
          ((D : ℝ)⁻¹ ^ 2 * (∑ d₁ : Fin D, ∑ d₂ : Fin D, k (p.2 d₁) (p.2 d₂)) -
           2 * ((D : ℝ)⁻¹ ^ 2 * (∑ d₁ : Fin D, ∑ d₂ : Fin D, k (p.2 d₁) (p.1 d₂))) +
           (D : ℝ)⁻¹ ^ 2 * (∑ d₁ : Fin D, ∑ d₂ : Fin D, k (p.1 d₁) (p.1 d₂))) :=
      funext fun p ↦ norm_empiricalMeanEmbedding_sub_eq hk p.2 p.1
    rw [heq]
    have h22 : Measurable (fun p : (Fin D → X) × (Fin D → X) ↦
        ∑ d₁ : Fin D, ∑ d₂ : Fin D, k (p.2 d₁) (p.2 d₂)) :=
      Finset.measurable_sum Finset.univ fun d₁ _ ↦
        Finset.measurable_sum Finset.univ fun d₂ _ ↦
          hk_meas.comp (Measurable.prodMk
            ((measurable_pi_apply d₁).comp measurable_snd)
            ((measurable_pi_apply d₂).comp measurable_snd))
    have h21 : Measurable (fun p : (Fin D → X) × (Fin D → X) ↦
        ∑ d₁ : Fin D, ∑ d₂ : Fin D, k (p.2 d₁) (p.1 d₂)) :=
      Finset.measurable_sum Finset.univ fun d₁ _ ↦
        Finset.measurable_sum Finset.univ fun d₂ _ ↦
          hk_meas.comp (Measurable.prodMk
            ((measurable_pi_apply d₁).comp measurable_snd)
            ((measurable_pi_apply d₂).comp measurable_fst))
    have h11 : Measurable (fun p : (Fin D → X) × (Fin D → X) ↦
        ∑ d₁ : Fin D, ∑ d₂ : Fin D, k (p.1 d₁) (p.1 d₂)) :=
      Finset.measurable_sum Finset.univ fun d₁ _ ↦
        Finset.measurable_sum Finset.univ fun d₂ _ ↦
          hk_meas.comp (Measurable.prodMk
            ((measurable_pi_apply d₁).comp measurable_fst)
            ((measurable_pi_apply d₂).comp measurable_fst))
    exact (((h22.const_mul _).sub ((h21.const_mul _).const_mul _)).add (h11.const_mul _)).sqrt
  have hdiff_int : Integrable diffPair (πν.prod πν) :=
    Integrable.of_bound hdiff_meas.aestronglyMeasurable (2 * Real.sqrt K) (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      linarith [norm_sub_le (empiricalMeanEmbedding hk p.2) (empiricalMeanEmbedding hk p.1),
        hemp_norm p.2, hemp_norm p.1])
  have hdesym :
      ∫ xs : Fin D → X, ‖hk.kernelMeanEmbedding ν - empiricalMeanEmbedding hk xs‖ ∂πν ≤
        ∫ p : (Fin D → X) × (Fin D → X), diffPair p ∂(πν.prod πν) := by
    have hlhs_int : Integrable
        (fun xs : Fin D → X ↦ ‖hk.kernelMeanEmbedding ν - empiricalMeanEmbedding hk xs‖) πν :=
      ((integrable_const _).sub hemp_int).norm
    refine (integral_mono_ae hlhs_int hdiff_int.integral_prod_left
      (ae_of_all πν fun xs ↦ ?_)).trans_eq (integral_prod diffPair hdiff_int).symm
    dsimp only [diffPair]
    have hmean : hk.kernelMeanEmbedding ν - empiricalMeanEmbedding hk xs =
        ∫ ys : Fin D → X, (empiricalMeanEmbedding hk ys - empiricalMeanEmbedding hk xs) ∂πν := by
      rw [integral_sub hemp_int (integrable_const _),
        integral_empiricalMeanEmbedding_pi hk hν hD, integral_const]
      simp [probReal_univ]
    rw [hmean]
    exact norm_integral_le_integral_norm _
  let radSum (ε : Fin D → ℤˣ) (xs : Fin D → X) : ℝ :=
    ‖∑ d : Fin D, ((ε d : ℤ) : ℝ) • hk.kolmogorovFeature (xs d)‖
  have hrad_meas : ∀ ε : Fin D → ℤˣ, Measurable (radSum ε) := fun ε ↦ by
    have heq : radSum ε = fun xs : Fin D → X ↦
        Real.sqrt (∑ d₁ : Fin D, ∑ d₂ : Fin D,
          ((ε d₁ : ℤ) : ℝ) * (((ε d₂ : ℤ) : ℝ) * k (xs d₁) (xs d₂))) :=
      funext fun xs ↦ norm_rademacher_kolmogorovFeature_eq hk ε xs
    rw [heq]
    exact (Finset.measurable_sum Finset.univ fun d₁ _ ↦
      Finset.measurable_sum Finset.univ fun d₂ _ ↦
        ((hk_meas.comp (Measurable.prodMk (measurable_pi_apply d₁)
          (measurable_pi_apply d₂))).const_mul _).const_mul _).sqrt
  have hrad_int : ∀ ε : Fin D → ℤˣ, Integrable (radSum ε) πν := fun ε ↦
    Integrable.of_bound (hrad_meas ε).aestronglyMeasurable ((D : ℝ) * Real.sqrt K)
      (ae_of_all πν fun xs ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        calc
          ‖∑ d : Fin D, ((ε d : ℤ) : ℝ) • hk.kolmogorovFeature (xs d)‖
              ≤ ∑ d : Fin D, ‖((ε d : ℤ) : ℝ) • hk.kolmogorovFeature (xs d)‖ := norm_sum_le _ _
          _ ≤ ∑ _d : Fin D, Real.sqrt K := by
                refine Finset.sum_le_sum fun d _ ↦ ?_
                rw [norm_smul, Real.norm_eq_abs]
                have habs : |((ε d : ℤ) : ℝ)| = 1 := by
                  rcases Int.units_eq_one_or (ε d) with h | h <;> simp [h]
                rw [habs, one_mul]
                exact hφ_norm (xs d)
          _ = (D : ℝ) * Real.sqrt K := by simp)
  have hswap : ∀ ε : Fin D → ℤˣ,
      ∫ p : (Fin D → X) × (Fin D → X), diffPair p ∂(πν.prod πν) ≤
        (D : ℝ)⁻¹ * (∫ xs, radSum ε xs ∂πν + ∫ ys, radSum (-ε) ys ∂πν) := fun ε ↦ by
    have hmp := measurePreserving_coordSwapPair ν ε
    have hmap_int :
        ∫ p, diffPair p ∂(πν.prod πν) = ∫ p, diffPair (coordSwapPair ε p) ∂(πν.prod πν) := by
      conv_lhs => rw [← hmp.map_eq]
      exact integral_map (measurable_coordSwapPair ε).aemeasurable hdiff_meas.aestronglyMeasurable
    rw [hmap_int]
    have hi1 : Integrable (fun p : (Fin D → X) × (Fin D → X) ↦ radSum (-ε) p.2) (πν.prod πν) :=
      (hrad_int (-ε)).comp_snd πν
    have hi2 : Integrable (fun p : (Fin D → X) × (Fin D → X) ↦ radSum ε p.1) (πν.prod πν) :=
      (hrad_int ε).comp_fst πν
    have hpt : ∀ p : (Fin D → X) × (Fin D → X),
        diffPair (coordSwapPair ε p) ≤ (D : ℝ)⁻¹ * (radSum (-ε) p.2 + radSum ε p.1) := fun p ↦ by
      dsimp only [diffPair]
      rw [empiricalMeanEmbedding_sub_coordSwapPair, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg D))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg D))
      have hsplit : (∑ d : Fin D, ((ε d : ℤ) : ℝ) •
          (hk.kolmogorovFeature (p.2 d) - hk.kolmogorovFeature (p.1 d))) =
          -(∑ d : Fin D, (((-ε) d : ℤ) : ℝ) • hk.kolmogorovFeature (p.2 d)) -
          (∑ d : Fin D, ((ε d : ℤ) : ℝ) • hk.kolmogorovFeature (p.1 d)) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        simp [smul_sub]
      rw [hsplit]
      calc
        ‖-(∑ d : Fin D, (((-ε) d : ℤ) : ℝ) • hk.kolmogorovFeature (p.2 d)) -
            (∑ d : Fin D, ((ε d : ℤ) : ℝ) • hk.kolmogorovFeature (p.1 d))‖
            ≤ ‖-(∑ d : Fin D, (((-ε) d : ℤ) : ℝ) • hk.kolmogorovFeature (p.2 d))‖ +
              ‖∑ d : Fin D, ((ε d : ℤ) : ℝ) • hk.kolmogorovFeature (p.1 d)‖ := norm_sub_le _ _
        _ = radSum (-ε) p.2 + radSum ε p.1 := by rw [norm_neg]
    calc
      ∫ p, diffPair (coordSwapPair ε p) ∂(πν.prod πν)
          ≤ ∫ p, (D : ℝ)⁻¹ * (radSum (-ε) p.2 + radSum ε p.1) ∂(πν.prod πν) :=
            integral_mono (hmp.integrable_comp_of_integrable hdiff_int)
              ((hi1.add hi2).const_mul _) hpt
      _ = (D : ℝ)⁻¹ * (∫ p, radSum (-ε) p.2 ∂(πν.prod πν) +
            ∫ p, radSum ε p.1 ∂(πν.prod πν)) := by
            rw [integral_const_mul, integral_add hi1 hi2]
      _ = (D : ℝ)⁻¹ * (∫ ys, radSum (-ε) ys ∂πν + ∫ xs, radSum ε xs ∂πν) := by
            rw [integral_prod_symm _ hi1, integral_prod _ hi2]
            simp
      _ = (D : ℝ)⁻¹ * (∫ xs, radSum ε xs ∂πν + ∫ ys, radSum (-ε) ys ∂πν) := by ring
  have havg :
      ∫ p : (Fin D → X) × (Fin D → X), diffPair p ∂(πν.prod πν) ≤
        (2 / (D : ℝ)) * ∫ xs, 𝔼 ε : Fin D → ℤˣ, radSum ε xs ∂πν := by
    have hle := Finset.le_expect (s := (Finset.univ : Finset (Fin D → ℤˣ)))
      Finset.univ_nonempty fun ε _ ↦ hswap ε
    have hneg : (𝔼 ε : Fin D → ℤˣ, ∫ ys, radSum (-ε) ys ∂πν) =
        𝔼 ε : Fin D → ℤˣ, ∫ xs, radSum ε xs ∂πν :=
      Fintype.expect_equiv (Equiv.neg (Fin D → ℤˣ)) _ _ fun _ ↦ rfl
    have hexp_int : (𝔼 ε : Fin D → ℤˣ, ∫ xs, radSum ε xs ∂πν) =
        ∫ xs, 𝔼 ε : Fin D → ℤˣ, radSum ε xs ∂πν := by
      simp_rw [Finset.expect_eq_sum_div_card]
      rw [← integral_finsetSum Finset.univ (fun ε _ ↦ hrad_int ε), integral_div]
    rw [← Finset.mul_expect, Finset.expect_add_distrib, hneg, hexp_int] at hle
    calc
      ∫ p, diffPair p ∂(πν.prod πν)
          ≤ (D : ℝ)⁻¹ * (2 * ∫ xs, 𝔼 ε : Fin D → ℤˣ, radSum ε xs ∂πν) := by linarith
      _ = (2 / (D : ℝ)) * ∫ xs, 𝔼 ε : Fin D → ℤˣ, radSum ε xs ∂πν := by ring
  have hsqrt_meas : Measurable (fun xs : Fin D → X ↦ Real.sqrt (∑ d : Fin D, k (xs d) (xs d))) :=
    (Finset.measurable_sum Finset.univ fun d _ ↦
      hk_meas.comp (Measurable.prodMk (measurable_pi_apply d) (measurable_pi_apply d))).sqrt
  have hsqrt_int : Integrable
      (fun xs : Fin D → X ↦ Real.sqrt (∑ d : Fin D, k (xs d) (xs d))) πν := by
    refine Integrable.of_bound hsqrt_meas.aestronglyMeasurable
      (Real.sqrt ((D : ℝ) * K)) (ae_of_all πν fun xs ↦ ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    calc
      ∑ d : Fin D, k (xs d) (xs d) ≤ ∑ _d : Fin D, K :=
        Finset.sum_le_sum fun d _ ↦ hk_bdd (xs d)
      _ = (D : ℝ) * K := by simp
  have hexp_rad_int : Integrable (fun xs : Fin D → X ↦ 𝔼 ε : Fin D → ℤˣ, radSum ε xs) πν := by
    simp_rw [Finset.expect_eq_sum_div_card]
    exact (integrable_finsetSum Finset.univ fun ε _ ↦ hrad_int ε).div_const _
  calc
    ∫ xs : Fin D → X, ‖hk.kernelMeanEmbedding ν - empiricalMeanEmbedding hk xs‖ ∂πν
        ≤ (2 / (D : ℝ)) * ∫ xs, 𝔼 ε : Fin D → ℤˣ, radSum ε xs ∂πν := hdesym.trans havg
    _ ≤ (2 / (D : ℝ)) * ∫ xs, Real.sqrt (∑ d : Fin D, k (xs d) (xs d)) ∂πν := by
          refine mul_le_mul_of_nonneg_left
            (integral_mono hexp_rad_int hsqrt_int fun xs ↦ ?_)
            (div_nonneg zero_le_two (Nat.cast_nonneg D))
          have hrad_le := expect_norm_rademacher_sum_le
            (fun d : Fin D ↦ hk.kolmogorovFeature (xs d))
          simp_rw [hk.norm_kolmogorovFeature_sq, RCLike.re_to_real] at hrad_le
          exact hrad_le

/-- Measurability of the empirical kernel mean embedding error as a function of `D` samples. -/
theorem measurable_empiricalErr {D : ℕ} {Xc : Type*} [MeasurableSpace Xc]
    {k : Xc → Xc → ℝ} (hk : Matrix.PosSemidef k)
    (hk_meas : Measurable (Function.uncurry k))
    {μ : Measure Xc} [SFinite μ] (hμ : Integrable hk.kolmogorovFeature μ) :
    Measurable (fun us : Fin D → Xc ↦
      ‖hk.kernelMeanEmbedding μ - empiricalMeanEmbedding hk us‖) := by
  have heq : (fun us : Fin D → Xc ↦ ‖hk.kernelMeanEmbedding μ - empiricalMeanEmbedding hk us‖) =
      fun us : Fin D → Xc ↦
        Real.sqrt
          (‖hk.kernelMeanEmbedding μ‖ ^ 2 -
           2 * ((D : ℝ)⁻¹ * ∑ d : Fin D, ∫ v, k (us d) v ∂μ) +
           (D : ℝ)⁻¹ ^ 2 * (∑ d₁ : Fin D, ∑ d₂ : Fin D, k (us d₁) (us d₂))) :=
    funext fun us ↦ norm_kernelMeanEmbedding_sub_empirical_eq hk hμ us
  rw [heq]
  have hint_meas : Measurable (fun u : Xc ↦ ∫ v, k u v ∂μ) :=
    hk_meas.stronglyMeasurable.integral_prod_right.measurable
  have hk_pair : ∀ d₁ d₂ : Fin D, Measurable (fun us : Fin D → Xc ↦ k (us d₁) (us d₂)) :=
    fun d₁ d₂ ↦ hk_meas.comp (Measurable.prodMk (measurable_pi_apply d₁) (measurable_pi_apply d₂))
  have hsum1 : Measurable (fun us : Fin D → Xc ↦ ∑ d : Fin D, ∫ v, k (us d) v ∂μ) :=
    Finset.measurable_sum Finset.univ fun d _ ↦ hint_meas.comp (measurable_pi_apply d)
  have hsum2 : Measurable (fun us : Fin D → Xc ↦
      ∑ d₁ : Fin D, ∑ d₂ : Fin D, k (us d₁) (us d₂)) :=
    Finset.measurable_sum Finset.univ fun d₁ _ ↦
      Finset.measurable_sum Finset.univ fun d₂ _ ↦ hk_pair d₁ d₂
  exact ((measurable_const.sub ((hsum1.const_mul _).const_mul _)).add
    (hsum2.const_mul _)).sqrt

/-- Integrability of the bounded empirical kernel mean embedding error over a probability
space. -/
theorem integrable_empiricalErr {G Xc : Type*} [MeasurableSpace G] [MeasurableSpace Xc] {D : ℕ}
    (hD : 0 < D) {k : Xc → Xc → ℝ} (hk : Matrix.PosSemidef k)
    {ν : Measure Xc} [IsProbabilityMeasure ν] (hν : Integrable hk.kolmogorovFeature ν)
    {K : ℝ} (hk_bdd : ∀ u, k u u ≤ K)
    {Ω : Measure G} [IsProbabilityMeasure Ω]
    {proj : G → Fin D → Xc} (hmeas : Measurable (fun ω ↦
      ‖hk.kernelMeanEmbedding ν - empiricalMeanEmbedding hk (proj ω)‖)) :
    Integrable (fun ω ↦ ‖hk.kernelMeanEmbedding ν - empiricalMeanEmbedding hk (proj ω)‖) Ω := by
  refine Integrable.of_bound hmeas.aestronglyMeasurable (2 * Real.sqrt K)
    (ae_of_all Ω fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have h1 : ‖hk.kernelMeanEmbedding ν‖ ≤ Real.sqrt K := by
    rw [hk.kernelMeanEmbedding_def]
    calc
      ‖∫ u, hk.kolmogorovFeature u ∂ν‖ ≤ ∫ u, ‖hk.kolmogorovFeature u‖ ∂ν :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _u, Real.sqrt K ∂ν :=
            integral_mono hν.norm (integrable_const _) fun u ↦
              Real.le_sqrt_of_sq_le (by simpa using hk_bdd u)
      _ = Real.sqrt K := by simp [probReal_univ]
  have h2 : ‖empiricalMeanEmbedding hk (proj ω)‖ ≤ Real.sqrt K := by
    rw [empiricalMeanEmbedding_def, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg D))]
    calc
      (D : ℝ)⁻¹ * ‖∑ d, hk.kolmogorovFeature (proj ω d)‖
          ≤ (D : ℝ)⁻¹ * ∑ d, ‖hk.kolmogorovFeature (proj ω d)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg D))
      _ ≤ (D : ℝ)⁻¹ * ∑ _d : Fin D, Real.sqrt K :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ ↦
              Real.le_sqrt_of_sq_le (by simpa using hk_bdd _))
              (inv_nonneg.mpr (Nat.cast_nonneg D))
      _ = Real.sqrt K := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hD.ne') _
  linarith [norm_sub_le (hk.kernelMeanEmbedding ν) (empiricalMeanEmbedding hk (proj ω))]

/-- Expected empirical kernel mean embedding error along a `D`-sample projection is bounded by
the Rademacher symmetrization trace bound. -/
theorem integral_empiricalErr_le {G Xc : Type*} [MeasurableSpace G] [MeasurableSpace Xc] {D : ℕ}
    (hD : 0 < D) {k : Xc → Xc → ℝ} (hk : Matrix.PosSemidef k)
    (hk_meas : Measurable (Function.uncurry k))
    (πc : G → Xc) (hπc : Measurable πc)
    {ν : Measure G} [IsProbabilityMeasure ν]
    (hν : Integrable hk.kolmogorovFeature (ν.map πc))
    {K : ℝ} (hk_bdd : ∀ u, k u u ≤ K)
    {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    {proj : Ω → Fin D → G}
    (hproj_map : μΩ.map (fun ω d ↦ πc (proj ω d)) = Measure.pi (fun _ : Fin D ↦ ν.map πc))
    (hproj_meas : Measurable (fun ω (d : Fin D) ↦ πc (proj ω d))) :
    ∫ ω, ‖hk.kernelMeanEmbedding (ν.map πc) -
        empiricalMeanEmbedding hk (fun d ↦ πc (proj ω d))‖ ∂μΩ ≤
      (2 / (D : ℝ)) * ∫ xs : Fin D → G, Real.sqrt (∑ d : Fin D, k (πc (xs d)) (πc (xs d)))
        ∂(Measure.pi fun _ : Fin D ↦ ν) := by
  let g : (Fin D → Xc) → ℝ := fun us ↦
    ‖hk.kernelMeanEmbedding (ν.map πc) - empiricalMeanEmbedding hk us‖
  have hg_meas : Measurable g := measurable_empiricalErr hk hk_meas hν
  have h1 : ∫ ω, g (fun d ↦ πc (proj ω d)) ∂μΩ =
      ∫ us : Fin D → Xc, g us ∂(Measure.pi fun _ : Fin D ↦ ν.map πc) := by
    rw [← hproj_map, integral_map hproj_meas.aemeasurable hg_meas.aestronglyMeasurable]
  have hpi_map :
      (Measure.pi (fun _ : Fin D ↦ ν)).map (fun (xs : Fin D → G) (d : Fin D) ↦ πc (xs d)) =
        Measure.pi (fun _ : Fin D ↦ ν.map πc) :=
    Measure.pi_map_pi (f := fun _ : Fin D ↦ πc) fun _ ↦ hπc.aemeasurable
  have htr_meas : Measurable (fun us : Fin D → Xc ↦ Real.sqrt (∑ d : Fin D, k (us d) (us d))) :=
    (Finset.measurable_sum Finset.univ fun d _ ↦
      hk_meas.comp (Measurable.prodMk (measurable_pi_apply d) (measurable_pi_apply d))).sqrt
  have hpi_meas : Measurable (fun (xs : Fin D → G) (d : Fin D) ↦ πc (xs d)) :=
    Measurable.of_eval fun d ↦ hπc.comp (measurable_pi_apply d)
  have h2 : ∫ us : Fin D → Xc, Real.sqrt (∑ d : Fin D, k (us d) (us d))
        ∂(Measure.pi fun _ : Fin D ↦ ν.map πc) =
      ∫ xs : Fin D → G, Real.sqrt (∑ d : Fin D, k (πc (xs d)) (πc (xs d)))
        ∂(Measure.pi fun _ : Fin D ↦ ν) := by
    rw [← hpi_map, integral_map hpi_meas.aemeasurable htr_meas.aestronglyMeasurable]
  rw [h1, ← h2]
  exact integral_norm_kernelMeanEmbedding_sub_empirical_le hk hk_meas hk_bdd hν hD

end SymmetrizationKernel

end Papers.arxiv_2412_09629
