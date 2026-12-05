module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Garg, Albert S. Berahas, Michał
   Dereziński, "Second-order Information Promotes Mini-Batch Robustness in Variance-Reduced
   Gradients", arXiv:2404.14758, https://arxiv.org/abs/2404.14758. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Concentration.MatrixBernstein.VectorDilation

/-!
# Vector/Matrix Bernstein Inequality (`arxiv-2404.14758`, Lemma 12)

Formalizes Lemma 12 (`appendix.tex`, Corollary 4.1 from `[minsker2011some]`, called "Matrix
Bernstein" in the appendix) via the dimension-free Hermitian dilation bound in
`PaperLib.Probability.Concentration.MatrixBernstein.VectorDilation`.

The appendix statement (`appendix.tex:111-116`) omits independence of `Y_1, ..., Y_m` and
positivity `0 < t`; both hypotheses are made explicit here.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2404_14758

section MatrixBernsteinLemma12

/-- General finite-dimensional real inner-product-space form of Lemma 12 (`appendix.tex`,
Corollary 4.1 from `[minsker2011some]`): for independent zero-mean random vectors
`Y : Fin m → Ω → E` with `‖Y i‖ < U` almost surely, variance proxy
`σ² = ∑ i, 𝔼 ‖Y i‖²`, and `0 < t` satisfying `σ² + t * U / 3 < t²`,
`μ.real {ω | t < ‖∑ i, Y i ω‖} ≤ 28 * exp(-(t² / 2) / (σ² + t * U / 3))`. -/
theorem lemma12_vector_bernstein {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} {Y : Fin m → Ω → E}
    (hY_ind : iIndepFun Y μ) (hY_meas : ∀ i : Fin m, AEMeasurable (Y i) μ)
    {U t : ℝ} (hY_mean : ∀ i : Fin m, ∫ ω, Y i ω ∂μ = 0)
    (hY_bdd : ∀ i : Fin m, ∀ᵐ ω ∂μ, ‖Y i ω‖ < U)
    (ht_pos : 0 < t)
    (ht_cond : (∑ i : Fin m, ∫ ω, ‖Y i ω‖ ^ 2 ∂μ) + t * U / 3 < t ^ 2) :
    let σ_sq : ℝ := ∑ i : Fin m, ∫ ω, ‖Y i ω‖ ^ 2 ∂μ
    μ.real {ω | t < ‖∑ i : Fin m, Y i ω‖} ≤
      28 * Real.exp (-(t ^ 2 / 2) / (σ_sq + t * U / 3)) := by
  intro σ_sq
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hemp : {ω : Ω | t < ‖∑ i : Fin 0, Y i ω‖} = ∅ := by
      ext ω
      simp [ht_pos.not_gt]
    rw [hemp, measureReal_empty]
    positivity
  · let i0 : Fin m := ⟨0, hm⟩
    have hU_pos : 0 < U := by
      obtain ⟨ω, hω⟩ := (hY_bdd i0).exists
      exact (norm_nonneg _).trans_lt hω
    have hσ_nn : 0 ≤ σ_sq :=
      Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
    have hY_le : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ U :=
      fun i _ ↦ (hY_bdd i).mono fun _ hω ↦ hω.le
    have hbern := probReal_norm_sum_indep_ge_le hY_ind hY_meas hU_pos.le hσ_nn
      (fun i _ ↦ hY_mean i) hY_le (le_rfl : ∑ i : Fin m, ∫ ω, ‖Y i ω‖ ^ 2 ∂μ ≤ σ_sq)
      ht_pos.le (Or.inl ht_pos)
    have hsub : {ω | t < ‖∑ i : Fin m, Y i ω‖} ⊆ {ω | t ≤ ‖∑ i : Fin m, Y i ω‖} :=
      Set.ofPred_subset_ofPred.mpr fun _ hω ↦ hω.le
    have h4_le : (4 : ℝ) * Real.exp (-(t ^ 2 / 2) / (σ_sq + U * t / 3)) ≤
        28 * Real.exp (-(t ^ 2 / 2) / (σ_sq + t * U / 3)) := by
      rw [mul_comm U t]
      have hexp := Real.exp_nonneg (-(t ^ 2 / 2) / (σ_sq + t * U / 3))
      linarith
    exact (measureReal_mono hsub).trans (hbern.trans h4_le)

/-- Lemma 12 (`appendix.tex:111-116`, Matrix Bernstein: Corollary 4.1 from `[minsker2011some]`)
for independent zero-mean complex random vectors `Y_1, ..., Y_m : Ω → EuclideanSpace ℂ ι`
with `‖Y_i‖ < U` almost surely, `σ² = ∑ i, 𝔼 ‖Y_i‖²`, and `0 < t` satisfying
`σ² + t * U / 3 < t²`. -/
theorem lemma12_matrix_bernstein {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} {Y : Fin m → Ω → EuclideanSpace ℂ ι}
    (hY_ind : iIndepFun Y μ) (hY_meas : ∀ i : Fin m, AEMeasurable (Y i) μ)
    {U t : ℝ} (hY_mean : ∀ i : Fin m, ∫ ω, Y i ω ∂μ = 0)
    (hY_bdd : ∀ i : Fin m, ∀ᵐ ω ∂μ, ‖Y i ω‖ < U)
    (ht_pos : 0 < t)
    (ht_cond : (∑ i : Fin m, ∫ ω, ‖Y i ω‖ ^ 2 ∂μ) + t * U / 3 < t ^ 2) :
    let σ_sq : ℝ := ∑ i : Fin m, ∫ ω, ‖Y i ω‖ ^ 2 ∂μ
    μ.real {ω | t < ‖∑ i : Fin m, Y i ω‖} ≤
      28 * Real.exp (-(t ^ 2 / 2) / (σ_sq + t * U / 3)) := by
  let _ : InnerProductSpace ℝ (EuclideanSpace ℂ ι) := InnerProductSpace.complexToReal
  exact lemma12_vector_bernstein hY_ind hY_meas hY_mean hY_bdd ht_pos ht_cond

end MatrixBernsteinLemma12

end Papers.arxiv_2404_14758
