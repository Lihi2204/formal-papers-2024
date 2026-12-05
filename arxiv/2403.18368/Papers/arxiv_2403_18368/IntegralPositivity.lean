module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyal Neuman, Sturmius Tuschmann, "The
   Mercer-Young Theorem for Matrix-Valued Kernels on Separable Metric Spaces", arXiv:2403.18368,
   https://arxiv.org/abs/2403.18368, DOI: https://doi.org/10.1007/s11117-025-01123-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2403_18368.MatrixKernels

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integral Positivity of Positive-Definite Matrix-Valued Kernels

This module proves that every bounded continuous positive-definite real matrix-valued kernel on a
separable metric Borel space is integrally positive definite with respect to `L¹` for any locally
finite Borel measure. Rather than invoking the infinite-dimensional Mercer expansion, the finite-
measure case is established directly under standard Lean axioms via a finite-dimensional
product-probability moment argument, truncation, and dominated convergence, and then extended to
locally finite measures via a monotone open finite-measure exhaustion.

## Main declarations

* `Papers.arxiv_2403_18368.measurePreserving_eval_prod`: two distinct coordinate projections out of
  a finite power of a probability measure preserve the product measure.
* `Papers.arxiv_2403_18368.integral_prod_kernel_quadForm_nonneg_of_bounded_of_isFiniteMeasure`:
  product integral nonnegativity of the kernel quadratic form for bounded `AEStronglyMeasurable`
  functions with respect to a finite measure.
* `Papers.arxiv_2403_18368.isIntegrallyPosDefL1_of_isPosDefRealMatrixKernel_of_isFiniteMeasure`:
  Case 1 of `(i) ⇒ (iii)` for finite Borel measures on second-countable spaces.
* `Papers.arxiv_2403_18368.exists_monotone_open_covering_measure_lt_top`: every locally finite
  measure on a second-countable space admits a monotone covering by open sets of finite measure.
* `Papers.arxiv_2403_18368.isIntegrallyPosDefL1_of_isPosDefRealMatrixKernel`: Case 2 (full
  implication `(i) ⇒ (iii)`) for locally finite Borel measures on separable metric spaces.

## Source correspondence

Anchored to `mercer-young.tex` (E. Neuman and S. Tuschmann,
*The Mercer-Young Theorem for Matrix-Valued Kernels on Separable Metric Spaces*,
`arXiv:2403.18368`):

* Theorem 1.2 (`(i) ⇒ (iii)`, (1.1) implies (1.3) in Section 2):
  - Case 1 (finite measure) —
    `Papers.arxiv_2403_18368.isIntegrallyPosDefL1_of_isPosDefRealMatrixKernel_of_isFiniteMeasure`.
  - Case 2 (locally finite measure on separable metric space) —
    `Papers.arxiv_2403_18368.isIntegrallyPosDefL1_of_isPosDefRealMatrixKernel`.
-/

public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory TopologicalSpace
open scoped ENNReal Topology

namespace Papers.arxiv_2403_18368

section ProductProjection

/-- Two distinct coordinate projections from the `k`-fold product of a probability measure `ν`
preserve the product measure `ν.prod ν`. -/
theorem measurePreserving_eval_prod {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    MeasurePreserving (fun ω : Fin k → X ↦ (ω i, ω j)) (Measure.pi fun _ ↦ ν) (ν.prod ν) := by
  have hmeas : Measurable (fun ω : Fin k → X ↦ (ω i, ω j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  refine ⟨hmeas, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas (hs.prod ht)]
  let g : Fin k → Set X := fun m ↦ if m = i then s else if m = j then t else Set.univ
  have hpre :
      (fun ω : Fin k → X ↦ (ω i, ω j)) ⁻¹' (s ×ˢ t) = Set.pi Set.univ g := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_const]
    constructor
    · rintro ⟨hsi, htj⟩ m
      dsimp [g]
      split_ifs with hmi hmj
      · exact hmi ▸ hsi
      · exact hmj ▸ htj
      · trivial
    · intro hm
      refine ⟨?_, ?_⟩
      · simpa [g] using hm i
      · simpa [g, hij.symm] using hm j
  rw [hpre, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ (fun m ↦ ν (g m)) (Finset.mem_univ i)]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun m ↦ ν (g m)) hj_mem]
  have hrest : ∏ m ∈ (Finset.univ.erase i).erase j, ν (g m) = 1 := by
    refine Finset.prod_eq_one fun m hm ↦ ?_
    have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
    have hmi : m ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
    simp [g, hmi, hmj]
  simp [g, hij.symm, hrest]

end ProductProjection

section FiniteMeasureCase

private theorem integral_comp_of_measurePreserving {α β G : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : α → β} (hφ : MeasurePreserving φ μ ν) {g : β → G} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (φ x) ∂μ = ∫ y, g y ∂ν := by
  have hg' : AEStronglyMeasurable g (Measure.map φ μ) := hφ.map_eq.symm ▸ hg
  rw [← integral_map hφ.aemeasurable hg', hφ.map_eq]

private theorem integral_prod_kernel_quadForm_nonneg_of_bounded_of_isProbabilityMeasure
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] {N : ℕ} {ν : Measure X} [IsProbabilityMeasure ν]
    {K : X × X → Matrix (Fin N) (Fin N) ℝ} (hK_cont : Continuous K)
    (hK_bdd : IsBoundedMatrixKernel K) (hK_pd : IsPosDefRealMatrixKernel K)
    {f : X → Fin N → ℝ} (hf_meas : AEStronglyMeasurable f ν)
    (hf_bdd : ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B) :
    0 ≤ ∫ p : X × X, f p.1 ⬝ᵥ (K p *ᵥ f p.2) ∂(ν.prod ν) := by
  classical
  obtain ⟨B, hB⟩ := hf_bdd
  have hf_int : Integrable f ν := (integrable_const B).mono' hf_meas (Eventually.of_forall hB)
  have hprod_int : Integrable (fun p : X × X ↦ f p.1 ⬝ᵥ (K p *ᵥ f p.2)) (ν.prod ν) :=
    integrable_prod_kernel_quadForm hK_cont hK_bdd hf_int
  obtain ⟨C, hC0, hC⟩ := hK_bdd.exists_nonneg_entry_bound
  have hdiag_meas : AEStronglyMeasurable (fun x ↦ f x ⬝ᵥ (K (x, x) *ᵥ f x)) ν := by
    have hsum :
        (fun x ↦ f x ⬝ᵥ (K (x, x) *ᵥ f x)) =
          fun x ↦ ∑ l : Fin N, ∑ m : Fin N, f x l * K (x, x) l m * f x m := by
      ext x
      simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
    rw [hsum]
    refine Finset.aestronglyMeasurable_fun_sum _ fun l _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun m _ ↦ ?_
    have h1 : AEStronglyMeasurable (fun x ↦ f x l) ν :=
      (continuous_apply l).comp_aestronglyMeasurable hf_meas
    have hK_lm : AEStronglyMeasurable (fun x ↦ K (x, x) l m) ν :=
      ((hK_cont.comp (continuous_id.prodMk continuous_id)).matrix_elem l m).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun x ↦ f x m) ν :=
      (continuous_apply m).comp_aestronglyMeasurable hf_meas
    exact (h1.mul hK_lm).mul h2
  have hdiag_int : Integrable (fun x ↦ f x ⬝ᵥ (K (x, x) *ᵥ f x)) ν := by
    let B₀ : ℝ := max B 0
    have hB₀ : 0 ≤ B₀ := le_max_right _ _
    refine (integrable_const (((N : ℝ) ^ 2 * C) * B₀ * B₀)).mono' hdiag_meas
      (Eventually.of_forall fun x ↦ ?_)
    have hx_le : ‖f x‖ ≤ B₀ := (hB x).trans (le_max_left _ _)
    have hle := abs_dotProduct_mulVec_le_of_entry_bound hC0 (hC (x, x)) (f x) (f x)
    rw [Real.norm_eq_abs]
    refine hle.trans (mul_le_mul (mul_le_mul_of_nonneg_left hx_le (mul_nonneg (sq_nonneg _) hC0))
      hx_le (norm_nonneg _) (mul_nonneg (mul_nonneg (sq_nonneg _) hC0) hB₀))
  let D : ℝ := ∫ x, f x ⬝ᵥ (K (x, x) *ᵥ f x) ∂ν
  let I : ℝ := ∫ p : X × X, f p.1 ⬝ᵥ (K p *ᵥ f p.2) ∂(ν.prod ν)
  have hineq : ∀ k : ℕ, 2 ≤ k → 0 ≤ D / ((k : ℝ) - 1) + I := by
    intro k hk
    let P : Measure (Fin k → X) := Measure.pi fun _ ↦ ν
    have hsum_nonneg :
        0 ≤ ∫ ω, ∑ i : Fin k, ∑ j : Fin k, f (ω i) ⬝ᵥ (K (ω i, ω j) *ᵥ f (ω j)) ∂P := by
      refine integral_nonneg fun ω ↦ ?_
      exact isPosDefRealMatrixKernel_iff.mp hK_pd k ω (fun i ↦ f (ω i))
    have hterm_int :
        ∀ i j : Fin k,
          Integrable (fun ω : Fin k → X ↦ f (ω i) ⬝ᵥ (K (ω i, ω j) *ᵥ f (ω j))) P := by
      intro i j
      by_cases hij : i = j
      · subst hij
        exact (measurePreserving_eval (fun _ : Fin k ↦ ν) i).integrable_comp_of_integrable
          hdiag_int
      · exact (measurePreserving_eval_prod hij).integrable_comp_of_integrable hprod_int
    have hterm_val :
        ∀ i j : Fin k,
          ∫ ω : Fin k → X, f (ω i) ⬝ᵥ (K (ω i, ω j) *ᵥ f (ω j)) ∂P =
            if i = j then D else I := by
      intro i j
      split_ifs with hij
      · subst hij
        exact integral_comp_of_measurePreserving (measurePreserving_eval (fun _ : Fin k ↦ ν) i)
          hdiag_int.aestronglyMeasurable
      · exact integral_comp_of_measurePreserving (measurePreserving_eval_prod hij)
          hprod_int.aestronglyMeasurable
    have hint_eq :
        (∫ ω : Fin k → X,
          ∑ i : Fin k, ∑ j : Fin k, f (ω i) ⬝ᵥ (K (ω i, ω j) *ᵥ f (ω j)) ∂P) =
          (k : ℝ) * D + (k : ℝ) * ((k : ℝ) - 1) * I := by
      rw [integral_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ hterm_int i j]
      simp_rw [integral_finsetSum _ fun j _ ↦ hterm_int _ j, hterm_val]
      have hrow (i : Fin k) :
          (∑ j : Fin k, if i = j then D else I) = D + ((k : ℝ) - 1) * I := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hdiag_i : (if i = i then D else I) = D := by simp
        have hoff :
            ∑ j ∈ Finset.univ.erase i, (if i = j then D else I) =
              ∑ _j ∈ Finset.univ.erase i, I :=
          Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj).symm]
        rw [hdiag_i, hoff, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hk
        rw [Nat.cast_sub hk1, Nat.cast_one]
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hpos_sum : 0 ≤ (k : ℝ) * D + (k : ℝ) * ((k : ℝ) - 1) * I := hint_eq ▸ hsum_nonneg
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) hk)
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hden_pos : 0 < (k : ℝ) * ((k : ℝ) - 1) := mul_pos hk_pos hk1_pos
    have hdiv :
        ((k : ℝ) * D + (k : ℝ) * ((k : ℝ) - 1) * I) / ((k : ℝ) * ((k : ℝ) - 1)) =
          D / ((k : ℝ) - 1) + I := by
      field_simp [hk_pos.ne', hk1_pos.ne']
    rw [← hdiv]
    exact div_nonneg hpos_sum hden_pos.le
  have htend_sub : Tendsto (fun k : ℕ ↦ (k : ℝ) - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  have htend : Tendsto (fun k : ℕ ↦ D / ((k : ℝ) - 1) + I) atTop (𝓝 (0 + I)) :=
    (tendsto_const_nhds.div_atTop htend_sub).add tendsto_const_nhds
  simpa [I] using ge_of_tendsto htend (eventually_atTop.mpr ⟨2, hineq⟩)

/-- For a continuous bounded positive-definite real matrix-valued kernel `K` on a
second-countable Borel space and a finite measure `μ`, the product integral of the quadratic form
`p ↦ f p.1 ⬝ᵥ (K p *ᵥ f p.2)` is nonnegative for every bounded `μ`-a.e.-strongly-measurable
function `f : X → Fin N → ℝ`. -/
theorem integral_prod_kernel_quadForm_nonneg_of_bounded_of_isFiniteMeasure
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] {N : ℕ} {μ : Measure X} [IsFiniteMeasure μ]
    {K : X × X → Matrix (Fin N) (Fin N) ℝ} (hK_cont : Continuous K)
    (hK_bdd : IsBoundedMatrixKernel K) (hK_pd : IsPosDefRealMatrixKernel K)
    {f : X → Fin N → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hf_bdd : ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B) :
    0 ≤ ∫ p : X × X, f p.1 ⬝ᵥ (K p *ᵥ f p.2) ∂(μ.prod μ) := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp
  let c : ℝ≥0∞ := (μ Set.univ)⁻¹
  let ν : Measure X := c • μ
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasureSMul
  have hf_meas_ν : AEStronglyMeasurable f ν := hf_meas.mono_ac Measure.smul_absolutelyContinuous
  have hν_nonneg : 0 ≤ ∫ p : X × X, f p.1 ⬝ᵥ (K p *ᵥ f p.2) ∂(ν.prod ν) :=
    integral_prod_kernel_quadForm_nonneg_of_bounded_of_isProbabilityMeasure hK_cont hK_bdd hK_pd
      hf_meas_ν hf_bdd
  have hprod_eq : ν.prod ν = (c * c) • (μ.prod μ) := by
    dsimp [ν]
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  rw [hprod_eq, integral_smul_measure, smul_eq_mul, ENNReal.toReal_mul] at hν_nonneg
  have hc_pos : 0 < c.toReal := by
    have hμ0 : μ Set.univ ≠ 0 := NeZero.ne (μ Set.univ)
    have hμ_top : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
    have hpos : 0 < (μ Set.univ).toReal := ENNReal.toReal_pos hμ0 hμ_top
    simpa [c, ENNReal.toReal_inv] using inv_pos.mpr hpos
  exact nonneg_of_mul_nonneg_right hν_nonneg (mul_pos hc_pos hc_pos)

/-- A continuous bounded positive-definite real matrix-valued kernel on a second-countable Borel
space is integrally positive definite with respect to `L¹` for every finite Borel measure. -/
theorem isIntegrallyPosDefL1_of_isPosDefRealMatrixKernel_of_isFiniteMeasure
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] {N : ℕ} {μ : Measure X} [IsFiniteMeasure μ]
    {K : X × X → Matrix (Fin N) (Fin N) ℝ} (hK_cont : Continuous K)
    (hK_bdd : IsBoundedMatrixKernel K) (hK_pd : IsPosDefRealMatrixKernel K) :
    IsIntegrallyPosDefL1 μ K := by
  classical
  rw [isIntegrallyPosDefL1_iff]
  intro f hf
  rw [← integral_prod_kernel_quadForm hK_cont hK_bdd hf]
  let fM : ℕ → X → Fin N → ℝ := fun M x ↦ if ‖f x‖ ≤ (M : ℝ) then f x else 0
  have hfM_meas (M : ℕ) : AEStronglyMeasurable (fM M) μ := by
    have h_eq : fM M = ({x : X | ‖f x‖ ≤ (M : ℝ)}).indicator f := by
      ext x
      simp [fM, Set.indicator]
    rw [h_eq]
    exact hf.aestronglyMeasurable.indicator₀
      (hf.aestronglyMeasurable.norm.nullMeasurableSet_le aestronglyMeasurable_const)
  have hfM_norm_le (M : ℕ) (x : X) : ‖fM M x‖ ≤ ‖f x‖ := by
    by_cases hx : ‖f x‖ ≤ (M : ℝ)
    · simp [fM, hx]
    · simp [fM, hx, norm_nonneg]
  have hfM_int (M : ℕ) : Integrable (fM M) μ :=
    hf.mono (hfM_meas M) (Eventually.of_forall (hfM_norm_le M))
  have hfM_bdd (M : ℕ) : ∃ B : ℝ, ∀ x, ‖fM M x‖ ≤ B := by
    refine ⟨(M : ℝ), fun x ↦ ?_⟩
    by_cases hx : ‖f x‖ ≤ (M : ℝ)
    · simp [fM, hx]
    · simp [fM, hx, Nat.cast_nonneg]
  have hnonneg (M : ℕ) :
      0 ≤ ∫ p : X × X, fM M p.1 ⬝ᵥ (K p *ᵥ fM M p.2) ∂(μ.prod μ) :=
    integral_prod_kernel_quadForm_nonneg_of_bounded_of_isFiniteMeasure hK_cont hK_bdd hK_pd
      (hfM_meas M) (hfM_bdd M)
  obtain ⟨C, hC0, hC⟩ := hK_bdd.exists_nonneg_entry_bound
  let bound : X × X → ℝ := fun p ↦ ((N : ℝ) ^ 2 * C * ‖f p.1‖) * ‖f p.2‖
  have hbound_int : Integrable bound (μ.prod μ) :=
    (hf.norm.const_mul ((N : ℝ) ^ 2 * C)).mul_prod hf.norm
  have hF_meas (M : ℕ) :
      AEStronglyMeasurable (fun p : X × X ↦ fM M p.1 ⬝ᵥ (K p *ᵥ fM M p.2)) (μ.prod μ) :=
    aestronglyMeasurable_kernel_quadForm hK_cont (hfM_int M)
  have hF_bound (M : ℕ) :
      ∀ᵐ p ∂(μ.prod μ), ‖fM M p.1 ⬝ᵥ (K p *ᵥ fM M p.2)‖ ≤ bound p := by
    refine Eventually.of_forall fun p ↦ ?_
    have hle := abs_dotProduct_mulVec_le_of_entry_bound hC0 (hC p) (fM M p.1) (fM M p.2)
    rw [Real.norm_eq_abs]
    refine hle.trans ?_
    have hmul :
        ((N : ℝ) ^ 2 * C) * ‖fM M p.1‖ * ‖fM M p.2‖ ≤
          ((N : ℝ) ^ 2 * C) * ‖f p.1‖ * ‖f p.2‖ :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (hfM_norm_le M p.1) (mul_nonneg (sq_nonneg _) hC0))
        (hfM_norm_le M p.2) (norm_nonneg _)
        (mul_nonneg (mul_nonneg (sq_nonneg _) hC0) (norm_nonneg _))
    simpa [bound, mul_assoc] using hmul
  have hF_lim :
      ∀ᵐ p ∂(μ.prod μ),
        Tendsto (fun M ↦ fM M p.1 ⬝ᵥ (K p *ᵥ fM M p.2)) atTop
          (𝓝 (f p.1 ⬝ᵥ (K p *ᵥ f p.2))) := by
    refine Eventually.of_forall fun p ↦ ?_
    obtain ⟨M₀, hM₀⟩ := exists_nat_ge (max ‖f p.1‖ ‖f p.2‖)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M₀, fun M hM ↦ ?_⟩)
    have hM' : (M₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hp1 : ‖f p.1‖ ≤ (M : ℝ) := (le_max_left _ _).trans (hM₀.trans hM')
    have hp2 : ‖f p.2‖ ≤ (M : ℝ) := (le_max_right _ _).trans (hM₀.trans hM')
    simp [fM, hp1, hp2]
  have htend := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
  exact ge_of_tendsto htend (Eventually.of_forall hnonneg)

end FiniteMeasureCase

section LocallyFiniteMeasureCase

/-- Every locally finite measure on a second-countable topological space admits a monotone covering
by open sets of finite measure. -/
theorem exists_monotone_open_covering_measure_lt_top
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] :
    ∃ U : ℕ → Set X, Monotone U ∧ (∀ s, IsOpen (U s)) ∧ (∀ s, μ (U s) < ⊤) ∧
      (⋃ s, U s) = Set.univ := by
  let S := μ.finiteSpanningSetsInOpen'
  let U : ℕ → Set X := fun s ↦ ⋃ k ∈ Set.Iic s, S.set k
  refine ⟨U, fun s t hst ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, ?_⟩
  · exact Set.biUnion_mono (fun _ hk ↦ le_trans hk hst) fun _ _ ↦ Set.Subset.rfl
  · exact isOpen_biUnion fun k _ ↦ S.set_mem k
  · exact measure_biUnion_lt_top (Set.finite_le_nat s) fun k _ ↦ S.finite k
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    have hx : x ∈ ⋃ k, S.set k := by rw [S.spanning]; trivial
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨k, Set.mem_biUnion (Set.mem_Iic.mpr (le_refl k)) hk⟩

/-- A continuous bounded positive-definite real matrix-valued kernel on a separable metric Borel
space is integrally positive definite with respect to `L¹` for every locally finite Borel
measure. -/
theorem isIntegrallyPosDefL1_of_isPosDefRealMatrixKernel
    {X : Type*} [MetricSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {N : ℕ} {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {K : X × X → Matrix (Fin N) (Fin N) ℝ} (hK_cont : Continuous K)
    (hK_bdd : IsBoundedMatrixKernel K) (hK_pd : IsPosDefRealMatrixKernel K) :
    IsIntegrallyPosDefL1 μ K := by
  rw [isIntegrallyPosDefL1_iff]
  intro f hf
  rw [← integral_prod_kernel_quadForm hK_cont hK_bdd hf]
  obtain ⟨U, hU_mono, hU_open, hU_fin, hU_univ⟩ :=
    exists_monotone_open_covering_measure_lt_top μ
  have hU_meas (s : ℕ) : MeasurableSet (U s) := (hU_open s).measurableSet
  let g : X × X → ℝ := fun p ↦ f p.1 ⬝ᵥ (K p *ᵥ f p.2)
  let F : ℕ → X × X → ℝ := fun s p ↦ (U s ×ˢ U s).indicator g p
  have hnonneg (s : ℕ) : 0 ≤ ∫ p : X × X, F s p ∂(μ.prod μ) := by
    let μs : Measure X := μ.restrict (U s)
    have hμs_fin : IsFiniteMeasure μs :=
      ⟨by simpa [μs, Measure.restrict_apply_univ] using hU_fin s⟩
    have hf_res : Integrable f μs := hf.restrict
    have hres_nonneg :
        0 ≤ ∫ x, ∫ y, f x ⬝ᵥ (K (x, y) *ᵥ f y) ∂μs ∂μs :=
      isIntegrallyPosDefL1_iff.mp
        (isIntegrallyPosDefL1_of_isPosDefRealMatrixKernel_of_isFiniteMeasure hK_cont hK_bdd hK_pd)
        f hf_res
    rw [← integral_prod_kernel_quadForm hK_cont hK_bdd hf_res] at hres_nonneg
    have hprod_res : μs.prod μs = (μ.prod μ).restrict (U s ×ˢ U s) :=
      Measure.prod_restrict (U s) (U s)
    rw [hprod_res, ← integral_indicator ((hU_meas s).prod (hU_meas s))] at hres_nonneg
    exact hres_nonneg
  have hg_int : Integrable g (μ.prod μ) := integrable_prod_kernel_quadForm hK_cont hK_bdd hf
  have hF_meas (s : ℕ) : AEStronglyMeasurable (F s) (μ.prod μ) :=
    (aestronglyMeasurable_kernel_quadForm hK_cont hf).indicator ((hU_meas s).prod (hU_meas s))
  have hF_bound (s : ℕ) : ∀ᵐ p ∂(μ.prod μ), ‖F s p‖ ≤ ‖g p‖ :=
    Eventually.of_forall fun p ↦ norm_indicator_le_norm_self _ _
  have hF_lim : ∀ᵐ p ∂(μ.prod μ), Tendsto (fun s ↦ F s p) atTop (𝓝 (g p)) := by
    refine Eventually.of_forall fun p ↦ ?_
    have hp1 : p.1 ∈ ⋃ s, U s := by rw [hU_univ]; trivial
    have hp2 : p.2 ∈ ⋃ s, U s := by rw [hU_univ]; trivial
    obtain ⟨s₁, hs₁⟩ := Set.mem_iUnion.mp hp1
    obtain ⟨s₂, hs₂⟩ := Set.mem_iUnion.mp hp2
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max s₁ s₂, fun s hs ↦ ?_⟩)
    have h1 : p.1 ∈ U s := hU_mono ((le_max_left s₁ s₂).trans hs) hs₁
    have h2 : p.2 ∈ U s := hU_mono ((le_max_right s₁ s₂).trans hs) hs₂
    simp [F, Set.indicator_of_mem (Set.mk_mem_prod h1 h2)]
  have htend := tendsto_integral_of_dominated_convergence (fun p ↦ ‖g p‖) hF_meas hg_int.norm
    hF_bound hF_lim
  exact ge_of_tendsto htend (Eventually.of_forall hnonneg)

end LocallyFiniteMeasureCase

end Papers.arxiv_2403_18368
