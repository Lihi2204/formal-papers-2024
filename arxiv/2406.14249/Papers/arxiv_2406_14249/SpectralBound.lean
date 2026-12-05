module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monse Guedes-Ayala, Pierre-Louis Poirion,
   Lars Schewe, Akiko Takeda, "Sparse Sub-gaussian Random Projections for Semidefinite
   Programming Relaxations", arXiv:2406.14249v1, https://arxiv.org/abs/2406.14249v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.SubgaussianMatrixRIP
public import Papers.arxiv_2406_14249.Defs
public import Papers.arxiv_2406_14249.SparseSubgaussian

import PaperLib.MeasureTheory.Function.OrliczSpace
import PaperLib.Probability.EmpiricalProcess.ExpPowerOrlicz
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Spectral-Norm Concentration for Sparse Sub-Gaussian Random Projections

Repaired non-asymptotic spectral-norm concentration bounds for sparse sub-Gaussian random
matrices from Section 3 of `arXiv:2406.14249`, formalized in Lean with standard axioms:

1. **Isotropic sparse sub-Gaussian matrix API**: rescaling `P` by `√k` yields
   `IsSparseSubgaussianIsotropicMatrix μ k n γ (fun ω ↦ √(k : ℝ) • P ω)`, whose entries are
   mutually independent, mean-zero, unit-second-moment, `γ⁻¹`-sub-Gaussian random variables, and
   whose columns yield mutually independent measurable functionals.
2. **Sphere-net and $\psi_1$-Orlicz Bernstein concentration**: combining a `(1/4)`-net of size at
   most `9 ^ k` on the Euclidean unit sphere `S^{k - 1}` with $\psi_2$-product $\psi_1$-Orlicz
   Bernstein concentration yields
   `‖n⁻¹ (Q Qᵀ) - I_k‖_2 ≤ ε` with probability at least
   `1 - 2 * 81 ^ k * exp (-((ε * γ / 384) ^ 2 * n))` (and
   `1 - 2 * exp (-((ε * γ / 384) ^ 2 * n - 5 * k))` plus the `(· - √(5k)) ^ 2` threshold form),
   transferring directly to `‖(k / n) (P Pᵀ) - I_k‖_2 ≤ ε` for normalized sparse sub-Gaussian
   projectors `P`.

## Main declarations

- `IsSparseSubgaussianProjector.mul_sqrt_isotropic`,
  `isProbabilityMeasure_of_isSparseSubgaussianIsotropicMatrix`,
  `IsSparseSubgaussianIsotropicMatrix.hasSubgaussianMGF_entry`,
  `IsSparseSubgaussianIsotropicMatrix.integral_entry_sq`,
  `IsSparseSubgaussianIsotropicMatrix.iIndepFun_entries`,
  `IsSparseSubgaussianIsotropicMatrix.iIndepFun_cols`.
- `lemma_subgaussian_spectral_bound_isotropic`,
  `lemma_subgaussian_spectral_bound_isotropic_exp`,
  `lemma_subgaussian_spectral_bound_isotropic_diff_sq`.
- `lemma_subgaussian_spectral_bound`, `lemma_subgaussian_spectral_bound_exp`,
  `lemma_subgaussian_spectral_bound_diff_sq`.

## Source correspondence

Corresponds to `main.tex`, Section 3
(`\label{sec: properties sub-gaussian RPs}`, lines 304–386):
- `\label{lemma: sub-gaussian spectral bound}`: `lemma_subgaussian_spectral_bound`,
  `lemma_subgaussian_spectral_bound_exp`, `lemma_subgaussian_spectral_bound_diff_sq`, and their
  isotropic counterparts `lemma_subgaussian_spectral_bound_isotropic*`.

## Formalization notes

In `main.tex`, Lemma 1 writes
`‖(1 / k) P Pᵀ - I_k‖_2 ≤ ε` with exponent `-(√ε γ k / C - √k)^2`. Because `E[P_{ij}^2] = 1 / k`,
the isotropic normalization is `(k / n) P Pᵀ - I_k` (equivalently `(1 / n) Q Qᵀ - I_k` for
`Q = √k P`), and the repaired sub-exponential Bernstein concentration gives quadratic scaling in
`ε * γ` and linear scaling in `n` inside the exponent (`-((ε * γ / 384) ^ 2 * n - 5 * k)`).
-/

@[expose] public section

namespace Papers.arxiv_2406_14249

open MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal

/-! ### 1. Isotropic Sparse Sub-Gaussian Matrix API -/

section IsotropicAPI

/-- Rescaling a normalized sparse sub-Gaussian projector `P` by `√k` yields an unnormalized
isotropic sparse sub-Gaussian matrix `Q = √k • P`. -/
theorem IsSparseSubgaussianProjector.mul_sqrt_isotropic {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {k n : ℕ} {γ : ℝ} {P : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hP : IsSparseSubgaussianProjector μ k n γ P) :
    IsSparseSubgaussianIsotropicMatrix μ k n γ (fun ω ↦ √(k : ℝ) • P ω) := by
  rcases hP with ⟨hk, hγ0, hγ1, B, G, q, hq, hPeq, hindep, hB, hG⟩
  refine ⟨hk, hγ0, hγ1, B, (fun i j ω ↦ √(k : ℝ) * G i j ω), q, hq, ?_, ?_, hB, ?_⟩
  · intro i j ω
    simp only [Matrix.smul_apply, smul_eq_mul, hPeq i j ω]
    ring
  · have hcomp : Sum.elim (Function.uncurry B)
          (Function.uncurry fun i j ω ↦ √(k : ℝ) * G i j ω) =
        fun idx ↦ (Sum.elim (fun (_ : Fin k × Fin n) (x : ℝ) ↦ x)
          (fun (_ : Fin k × Fin n) (x : ℝ) ↦ √(k : ℝ) * x) idx) ∘
          Sum.elim (Function.uncurry B) (Function.uncurry G) idx := by
      ext idx ω
      rcases idx with ⟨i, j⟩ | ⟨i, j⟩ <;> rfl
    rw [hcomp]
    refine hindep.comp
      (fun idx ↦ Sum.elim (fun (_ : Fin k × Fin n) (x : ℝ) ↦ x)
        (fun (_ : Fin k × Fin n) (x : ℝ) ↦ √(k : ℝ) * x) idx) ?_
    rintro (⟨i, j⟩ | ⟨i, j⟩)
    · exact measurable_id
    · exact measurable_const.mul measurable_id
  · intro i j
    have hlaw := gaussianReal_const_mul (hG i j) √(k : ℝ)
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hv : NNReal.mk (√(k : ℝ) ^ 2) (sq_nonneg _) * Real.toNNReal ((k : ℝ) * γ)⁻¹ =
        Real.toNNReal γ⁻¹ := by
      apply NNReal.eq
      rw [NNReal.coe_mul, NNReal.coe_mk, Real.sq_sqrt (Nat.cast_nonneg k),
        Real.coe_toNNReal _ (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg k) hγ0.le)),
        Real.coe_toNNReal _ (inv_nonneg.mpr hγ0.le)]
      field_simp [hk_ne, hγ0.ne']
    rw [mul_zero, hv] at hlaw
    exact hlaw

/-- Any measure supporting an `IsSparseSubgaussianIsotropicMatrix` is a probability measure. -/
lemma isProbabilityMeasure_of_isSparseSubgaussianIsotropicMatrix {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {k n : ℕ} {γ : ℝ}
    {Q : Ω → Matrix (Fin k) (Fin n) ℝ} (hQ : IsSparseSubgaussianIsotropicMatrix μ k n γ Q) :
    IsProbabilityMeasure μ := by
  obtain ⟨_, _, _, _, _, _, _, _, hindep, _, _⟩ := hQ
  exact hindep.isProbabilityMeasure

private lemma aemeasurable_entry_of_isSparseSubgaussianIsotropicMatrix {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {k n : ℕ} {γ : ℝ}
    {Q : Ω → Matrix (Fin k) (Fin n) ℝ} (hQ : IsSparseSubgaussianIsotropicMatrix μ k n γ Q)
    (i : Fin k) (j : Fin n) :
    AEMeasurable (fun ω ↦ Q ω i j) μ := by
  obtain ⟨_, _, _, B, G, _, _, hQeq, _, hB, hG⟩ := hQ
  have heq : (fun ω ↦ Q ω i j) = fun ω ↦ B i j ω * G i j ω := funext (hQeq i j)
  rw [heq]
  exact (hB i j).aemeasurable.mul (hG i j).aemeasurable

/-- Each entry `Q ω i j` of an isotropic sparse sub-Gaussian matrix has sub-Gaussian MGF with
parameter `Real.toNNReal γ⁻¹` (and hence zero mean). -/
theorem IsSparseSubgaussianIsotropicMatrix.hasSubgaussianMGF_entry {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {k n : ℕ} {γ : ℝ}
    {Q : Ω → Matrix (Fin k) (Fin n) ℝ} (hQ : IsSparseSubgaussianIsotropicMatrix μ k n γ Q)
    (i : Fin k) (j : Fin n) :
    HasSubgaussianMGF (fun ω ↦ Q ω i j) (Real.toNNReal γ⁻¹) μ := by
  have := isProbabilityMeasure_of_isSparseSubgaussianIsotropicMatrix hQ
  obtain ⟨_, _, _, B, G, _, _, hQeq, hindep, hB, hG⟩ := hQ
  have hBG : B i j ⟂ᵢ[μ] G i j :=
    hindep.indepFun (i := Sum.inl (i, j)) (j := Sum.inr (i, j)) (by simp)
  exact (hasSubgaussianMGF_bernoulli_mul_gaussianReal hBG (hB i j) (hG i j)).congr
    (ae_of_all _ fun ω ↦ (hQeq i j ω).symm)

/-- Each entry `Q ω i j` of an isotropic sparse sub-Gaussian matrix has second moment `1`. -/
theorem IsSparseSubgaussianIsotropicMatrix.integral_entry_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {k n : ℕ} {γ : ℝ} {Q : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hQ : IsSparseSubgaussianIsotropicMatrix μ k n γ Q) (i : Fin k) (j : Fin n) :
    Integrable (fun ω ↦ (Q ω i j) ^ 2) μ ∧ ∫ ω, (Q ω i j) ^ 2 ∂μ = 1 := by
  have := isProbabilityMeasure_of_isSparseSubgaussianIsotropicMatrix hQ
  obtain ⟨_, hγ0, _, B, G, q, hq, hQeq, hindep, hB, hG⟩ := hQ
  have hBG : B i j ⟂ᵢ[μ] G i j :=
    hindep.indepFun (i := Sum.inl (i, j)) (j := Sum.inr (i, j)) (by simp)
  have hsq := integral_sq_bernoulli_mul_gaussianReal hBG (hB i j) (hG i j)
  have heq : (fun ω ↦ (B i j ω * G i j ω) ^ 2) = fun ω ↦ (Q ω i j) ^ 2 := by
    ext ω; rw [hQeq i j ω]
  rw [heq] at hsq
  refine ⟨hsq.1, hsq.2.trans ?_⟩
  rw [hq, Real.coe_toNNReal _ (inv_nonneg.mpr hγ0.le), mul_inv_cancel₀ hγ0.ne']

/-- The entries `(i, j)` of an isotropic sparse sub-Gaussian matrix `Q` are mutually independent
across `Fin k × Fin n`. -/
theorem IsSparseSubgaussianIsotropicMatrix.iIndepFun_entries {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {k n : ℕ} {γ : ℝ} {Q : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hQ : IsSparseSubgaussianIsotropicMatrix μ k n γ Q) :
    iIndepFun (fun (p : Fin k × Fin n) (ω : Ω) ↦ Q ω p.1 p.2) μ := by
  have hP := hQ.smul_inv_sqrt.iIndepFun_entries
  have hk_pos : (0 : ℝ) < √(k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hQ.1)
  have hcomp : (fun (p : Fin k × Fin n) (ω : Ω) ↦ Q ω p.1 p.2) =
      fun (p : Fin k × Fin n) (ω : Ω) ↦ √(k : ℝ) * ((√(k : ℝ))⁻¹ • Q ω) p.1 p.2 := by
    ext p ω
    simp [Matrix.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hk_pos.ne']
  rw [hcomp]
  exact hP.comp (fun _ x ↦ √(k : ℝ) * x) fun _ ↦ measurable_const.mul measurable_id

/-- Any family of column-wise measurable functionals `φ j (fun i ↦ Q ω i j)` of an isotropic
sparse sub-Gaussian matrix is mutually independent across columns `j : Fin n`. -/
theorem IsSparseSubgaussianIsotropicMatrix.iIndepFun_cols {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {k n : ℕ} {γ : ℝ} {Q : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hQ : IsSparseSubgaussianIsotropicMatrix μ k n γ Q)
    (φ : Fin n → (Fin k → ℝ) → ℝ) (hφ : ∀ j, Measurable (φ j)) :
    iIndepFun (fun j ω ↦ φ j (fun i ↦ Q ω i j)) μ := by
  have := isProbabilityMeasure_of_isSparseSubgaussianIsotropicMatrix hQ
  have hent := hQ.iIndepFun_entries
  have hmeas_ent : ∀ p : Fin k × Fin n, AEMeasurable (fun ω ↦ Q ω p.1 p.2) μ := fun p ↦
    aemeasurable_entry_of_isSparseSubgaussianIsotropicMatrix hQ p.1 p.2
  have hpi := hent.map_fun_eq_pi_map hmeas_ent
  let ν : Fin n → Measure ℝ := fun j ↦ μ.map (fun ω ↦ φ j (fun i ↦ Q ω i j))
  let g : ∀ j : Fin n, (∀ _ : {p : Fin k × Fin n // p.2 = j}, ℝ) → ℝ :=
    fun j x ↦ φ j (fun i ↦ x ⟨(i, j), rfl⟩)
  have hg : ∀ j : Fin n, MeasurePreserving (g j)
      (Measure.pi fun p : {p : Fin k × Fin n // p.2 = j} ↦
        μ.map (fun ω ↦ Q ω p.1.1 p.1.2))
      (ν j) := by
    intro j
    have hmeas_gj : Measurable (g j) :=
      (hφ j).comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply
        (⟨(i, j), rfl⟩ : {p : Fin k × Fin n // p.2 = j}))
    refine ⟨hmeas_gj, ?_⟩
    let emb : Fin k ↪ Fin k × Fin n := ⟨fun i ↦ (i, j), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩
    have hcol_map : μ.map (fun ω i ↦ Q ω i j) =
        Measure.pi fun i : Fin k ↦ μ.map (fun ω ↦ Q ω i j) := by
      have hcol_ind := hent.precomp emb.injective
      exact hcol_ind.map_fun_eq_pi_map fun i ↦ hmeas_ent (i, j)
    have heqv : (Measure.pi fun p : {p : Fin k × Fin n // p.2 = j} ↦
          μ.map (fun ω ↦ Q ω p.1.1 p.1.2)).map (fun x i ↦ x ⟨(i, j), rfl⟩) =
        Measure.pi fun i : Fin k ↦ μ.map (fun ω ↦ Q ω i j) := by
      let eqv : {p : Fin k × Fin n // p.2 = j} ≃ Fin k :=
        { toFun := fun p ↦ p.1.1
          invFun := fun i ↦ ⟨(i, j), rfl⟩
          left_inv := by rintro ⟨⟨a, b⟩, rfl⟩; rfl
          right_inv := fun _ ↦ rfl }
      have hmp : MeasurePreserving (fun x i ↦ x ⟨(i, j), rfl⟩)
          (Measure.pi fun p : {p : Fin k × Fin n // p.2 = j} ↦
            μ.map (fun ω ↦ Q ω p.1.1 p.1.2))
          (Measure.pi fun i : Fin k ↦ μ.map (fun ω ↦ Q ω i j)) := by
        have h1 := TauCeti.measurePreserving_pi_comp_embedding
          (fun p : {p : Fin k × Fin n // p.2 = j} ↦ μ.map (fun ω ↦ Q ω p.1.1 p.1.2))
          (eqv.symm.toEmbedding)
        have hpi_eq : (fun i : Fin k ↦
              μ.map (fun ω ↦ Q ω (eqv.symm i).1.1 (eqv.symm i).1.2)) =
            (fun i : Fin k ↦ μ.map (fun ω ↦ Q ω i j)) := rfl
        simpa [eqv, hpi_eq] using h1
      exact hmp.map_eq
    have heq_g : (Measure.pi fun p : {p : Fin k × Fin n // p.2 = j} ↦
          μ.map (fun ω ↦ Q ω p.1.1 p.1.2)).map (g j) =
        ((Measure.pi fun p : {p : Fin k × Fin n // p.2 = j} ↦
          μ.map (fun ω ↦ Q ω p.1.1 p.1.2)).map (fun x i ↦ x ⟨(i, j), rfl⟩)).map (φ j) := by
      rw [Measure.map_map (hφ j) (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)]
      rfl
    rw [heq_g, heqv, ← hcol_map, (hφ j).aemeasurable.map_map_of_aemeasurable
      (AEMeasurable.of_eval fun i ↦ hmeas_ent (i, j))]
    rfl
  have hfib := TauCeti.measurePreserving_pi_fiberwise Prod.snd
    (fun p : Fin k × Fin n ↦ μ.map (fun ω ↦ Q ω p.1 p.2)) ν hg
  have hmeas_col : ∀ j : Fin n, AEMeasurable (fun ω ↦ φ j (fun i ↦ Q ω i j)) μ := fun j ↦
    (hφ j).comp_aemeasurable (AEMeasurable.of_eval fun i ↦ hmeas_ent (i, j))
  refine (iIndepFun_iff_map_fun_eq_pi_map hmeas_col).mpr ?_
  have hcomp_eq : (fun ω j ↦ φ j (fun i ↦ Q ω i j)) =
      (fun x j ↦ g j fun p ↦ x p.1) ∘ (fun ω (p : Fin k × Fin n) ↦ Q ω p.1 p.2) := rfl
  have hmeas_fib : Measurable (fun x : (Fin k × Fin n → ℝ) ↦
      fun j : Fin n ↦ g j fun p ↦ x p.1) := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    exact (hφ j).comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i, j))
  rw [hcomp_eq, ← hmeas_fib.aemeasurable.map_map_of_aemeasurable
    (AEMeasurable.of_eval hmeas_ent), hpi]
  exact hfib.map_eq

end IsotropicAPI

/-! ### 2. Sphere-Net and Orlicz Bernstein Spectral Bound -/

section SpectralConcentration

private lemma sphere_euclideanSpace_sum_sq {k : ℕ} {w : EuclideanSpace ℝ (Fin k)}
    (hw : w ∈ sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    ∑ i : Fin k, w.ofLp i ^ 2 = 1 := by
  have hnorm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  simpa [Real.norm_eq_abs, sq_abs, hnorm] using (EuclideanSpace.norm_sq_eq w).symm

private lemma hasSubgaussianMGF_dot_col {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k n : ℕ} {γ : ℝ} {Q : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hQ : IsSparseSubgaussianIsotropicMatrix μ k n γ Q)
    {w : EuclideanSpace ℝ (Fin k)} (hw : w ∈ sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
    (j : Fin n) :
    HasSubgaussianMGF (fun ω ↦ ∑ i : Fin k, w.ofLp i * Q ω i j) (Real.toNNReal γ⁻¹) μ := by
  have hγ0 : 0 < γ := hQ.2.1
  let emb : Fin k ↪ Fin k × Fin n := ⟨fun i ↦ (i, j), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩
  have hcol_ind : iIndepFun (fun i ω ↦ Q ω i j) μ := hQ.iIndepFun_entries.precomp emb.injective
  let c : Fin k → ℝ≥0 := fun i ↦ ⟨w.ofLp i ^ 2, sq_nonneg _⟩
  have hsum : HasSubgaussianMGF (fun ω ↦ ∑ i : Fin k, w.ofLp i * Q ω i j)
      (∑ i : Fin k, c i * Real.toNNReal γ⁻¹) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun
      (hcol_ind.comp (fun i y ↦ w.ofLp i * y) fun _ ↦ measurable_const.mul measurable_id)
      fun i _ ↦ (hQ.hasSubgaussianMGF_entry i j).const_mul (w.ofLp i)
  have hc_eq : (∑ i : Fin k, c i * Real.toNNReal γ⁻¹) = Real.toNNReal γ⁻¹ := by
    apply NNReal.eq
    have hsum_one : ∑ i : Fin k, ((c i : ℝ≥0) : ℝ) = 1 := by
      dsimp only [c]
      exact sphere_euclideanSpace_sum_sq hw
    rw [NNReal.coe_sum]
    simp_rw [NNReal.coe_mul]
    rw [← Finset.sum_mul, hsum_one, one_mul]
  rwa [hc_eq] at hsum

private lemma eLuxemburgNorm_two_dot_col_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k n : ℕ} {γ : ℝ} {Q : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hQ : IsSparseSubgaussianIsotropicMatrix μ k n γ Q)
    {w : EuclideanSpace ℝ (Fin k)} (hw : w ∈ sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
    (j : Fin n) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 2)
        (fun ω ↦ ∑ i : Fin k, w.ofLp i * Q ω i j) μ ≤ ENNReal.ofReal √(6 * γ⁻¹) := by
  have := isProbabilityMeasure_of_isSparseSubgaussianIsotropicMatrix hQ
  have hγ0 : 0 < γ := hQ.2.1
  have hsg := hasSubgaussianMGF_dot_col hQ hw j
  set s : ℝ := √(2 * γ⁻¹)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 2 * γ⁻¹ := Real.sq_sqrt (by positivity)
  have htail : ∀ t : ℝ, 0 ≤ t →
      μ {ω | t ≤ ‖∑ i : Fin k, w.ofLp i * Q ω i j‖} ≤
        ENNReal.ofReal (2 * Real.exp (-((t / s) ^ 2))) := fun t ht ↦ by
    have hpos_tail := hsg.measure_ge_le ht
    have hneg_tail := hsg.neg.measure_ge_le ht
    have hcoe : ((Real.toNNReal γ⁻¹ : ℝ≥0) : ℝ) = γ⁻¹ :=
      Real.coe_toNNReal _ (inv_nonneg.mpr hγ0.le)
    have hexp_eq : Real.exp (-t ^ 2 / (2 * (Real.toNNReal γ⁻¹ : ℝ))) =
        Real.exp (-((t / s) ^ 2)) := by
      congr 1
      rw [hcoe, div_pow, hs_sq, neg_div]
    rw [hexp_eq] at hpos_tail hneg_tail
    have hsub : {ω | t ≤ ‖∑ i : Fin k, w.ofLp i * Q ω i j‖} ⊆
        {ω | t ≤ ∑ i : Fin k, w.ofLp i * Q ω i j} ∪
          {ω | t ≤ -(∑ i : Fin k, w.ofLp i * Q ω i j)} := by
      intro ω hω
      simp only [Set.mem_union, Set.mem_ofPred_eq, Real.norm_eq_abs, le_abs] at hω ⊢
      exact hω
    have hreal_le : μ.real {ω | t ≤ ‖∑ i : Fin k, w.ofLp i * Q ω i j‖} ≤
        2 * Real.exp (-((t / s) ^ 2)) := by
      calc μ.real {ω | t ≤ ‖∑ i : Fin k, w.ofLp i * Q ω i j‖}
          ≤ μ.real ({ω | t ≤ ∑ i : Fin k, w.ofLp i * Q ω i j} ∪
              {ω | t ≤ -(∑ i : Fin k, w.ofLp i * Q ω i j)}) := measureReal_mono hsub
        _ ≤ μ.real {ω | t ≤ ∑ i : Fin k, w.ofLp i * Q ω i j} +
              μ.real {ω | t ≤ -(∑ i : Fin k, w.ofLp i * Q ω i j)} :=
            measureReal_union_le _ _
        _ ≤ Real.exp (-((t / s) ^ 2)) + Real.exp (-((t / s) ^ 2)) :=
            add_le_add hpos_tail hneg_tail
        _ = 2 * Real.exp (-((t / s) ^ 2)) := by ring
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hreal_le
  refine (eLuxemburgNorm_expPowerYoung_two_le_of_tail hsg.aestronglyMeasurable
    zero_lt_two hs_pos htail).trans_eq ?_
  congr 1
  rw [show (1 + 2 : ℝ) = 3 by norm_num, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  congr 1
  ring

private lemma integral_dot_col_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k n : ℕ} {γ : ℝ} {Q : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hQ : IsSparseSubgaussianIsotropicMatrix μ k n γ Q)
    (u v : EuclideanSpace ℝ (Fin k)) (j : Fin n) :
    Integrable (fun ω ↦
      (∑ i : Fin k, u.ofLp i * Q ω i j) * (∑ i : Fin k, v.ofLp i * Q ω i j)) μ ∧
    ∫ ω, (∑ i : Fin k, u.ofLp i * Q ω i j) * (∑ i : Fin k, v.ofLp i * Q ω i j) ∂μ =
      u.ofLp ⬝ᵥ v.ofLp := by
  have := isProbabilityMeasure_of_isSparseSubgaussianIsotropicMatrix hQ
  have hpair_int (a b : Fin k) :
      Integrable (fun ω ↦ (u.ofLp a * v.ofLp b) * (Q ω a j * Q ω b j)) μ := by
    by_cases hab : a = b
    · subst hab
      have hsq : (fun ω ↦ Q ω a j * Q ω a j) = fun ω ↦ (Q ω a j) ^ 2 := by
        ext ω; ring
      have h1 : Integrable (fun ω ↦ Q ω a j * Q ω a j) μ := by
        rw [hsq]
        exact (hQ.integral_entry_sq a j).1
      exact h1.const_mul (u.ofLp a * v.ofLp a)
    · have hind : (fun ω ↦ Q ω a j) ⟂ᵢ[μ] (fun ω ↦ Q ω b j) :=
        hQ.iIndepFun_entries.indepFun (i := (a, j)) (j := (b, j)) (by simp [hab])
      have hint_a := (hQ.hasSubgaussianMGF_entry a j).integrable
      have hint_b := (hQ.hasSubgaussianMGF_entry b j).integrable
      exact (IndepFun.integrable_mul hind hint_a hint_b).const_mul (u.ofLp a * v.ofLp b)
  have hexp : (fun ω ↦ (∑ i : Fin k, u.ofLp i * Q ω i j) *
        (∑ i : Fin k, v.ofLp i * Q ω i j)) =
      fun ω ↦ ∑ a : Fin k, ∑ b : Fin k, (u.ofLp a * v.ofLp b) * (Q ω a j * Q ω b j) := by
    ext ω
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hint : Integrable (fun ω ↦
      (∑ i : Fin k, u.ofLp i * Q ω i j) * (∑ i : Fin k, v.ofLp i * Q ω i j)) μ := by
    rw [hexp]
    exact integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ hpair_int a b
  refine ⟨hint, ?_⟩
  rw [hexp, integral_finsetSum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun b _ ↦ hpair_int a b]
  have hinner (a : Fin k) :
      ∫ ω, ∑ b : Fin k, (u.ofLp a * v.ofLp b) * (Q ω a j * Q ω b j) ∂μ =
        u.ofLp a * v.ofLp a := by
    rw [integral_finsetSum Finset.univ fun b _ ↦ hpair_int a b]
    have hterm (b : Fin k) :
        ∫ ω, (u.ofLp a * v.ofLp b) * (Q ω a j * Q ω b j) ∂μ =
          if a = b then u.ofLp a * v.ofLp a else 0 := by
      rw [integral_const_mul]
      by_cases hab : a = b
      · subst hab
        have hsq : (fun ω ↦ Q ω a j * Q ω a j) = fun ω ↦ (Q ω a j) ^ 2 := by
          ext ω; ring
        rw [hsq, (hQ.integral_entry_sq a j).2, mul_one]
        simp only [↓reduceIte]
      · have hind : (fun ω ↦ Q ω a j) ⟂ᵢ[μ] (fun ω ↦ Q ω b j) :=
          hQ.iIndepFun_entries.indepFun (i := (a, j)) (j := (b, j)) (by simp [hab])
        have hma := (hQ.hasSubgaussianMGF_entry a j).aestronglyMeasurable
        have hmb := (hQ.hasSubgaussianMGF_entry b j).aestronglyMeasurable
        have hza : ∫ ω, Q ω a j ∂μ = 0 :=
          HasSubgaussianMGF.integral_eq_zero (hQ.hasSubgaussianMGF_entry a j)
        rw [hind.integral_fun_mul_eq_mul_integral hma hmb, hza, zero_mul, mul_zero]
        simp only [hab, ↓reduceIte]
    simp_rw [hterm]
    simp
  simp_rw [hinner]
  rfl

private lemma dotProduct_gram_sub_one {k n : ℕ} (hn : 1 ≤ n)
    (Q : Matrix (Fin k) (Fin n) ℝ) (u v : Fin k → ℝ) :
    u ⬝ᵥ (((n : ℝ)⁻¹ • (Q * Qᵀ) - 1) *ᵥ v) =
      (n : ℝ)⁻¹ * ∑ j : Fin n,
        ((∑ i : Fin k, u i * Q i j) * (∑ i : Fin k, v i * Q i j) - u ⬝ᵥ v) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hquad : u ⬝ᵥ ((Q * Qᵀ) *ᵥ v) =
      ∑ j : Fin n, (∑ a : Fin k, u a * Q a j) * (∑ b : Fin k, v b * Q b j) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
    calc ∑ a : Fin k, u a * ∑ b : Fin k, (∑ j : Fin n, Q a j * Q b j) * v b
        = ∑ a : Fin k, ∑ b : Fin k, ∑ j : Fin n, (u a * Q a j) * (v b * Q b j) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ a : Fin k, ∑ j : Fin n, ∑ b : Fin k, (u a * Q a j) * (v b * Q b j) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = ∑ j : Fin n, ∑ a : Fin k, ∑ b : Fin k, (u a * Q a j) * (v b * Q b j) :=
          Finset.sum_comm
      _ = ∑ j : Fin n, (∑ a : Fin k, u a * Q a j) * (∑ b : Fin k, v b * Q b j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul_sum]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, hquad, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

private lemma pair_tail_le_of_isSparseSubgaussianIsotropicMatrix {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {k n : ℕ} {γ : ℝ} {Q : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hQ : IsSparseSubgaussianIsotropicMatrix μ k n γ Q) (hn : 1 ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {u v : EuclideanSpace ℝ (Fin k)} (hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
    (hv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    μ.real {ω | ε / 2 < |u.ofLp ⬝ᵥ (((n : ℝ)⁻¹ • (Q ω * (Q ω)ᵀ) - 1) *ᵥ v.ofLp)|} ≤
      2 * Real.exp (-((ε * γ / 384) ^ 2 * n)) := by
  have := isProbabilityMeasure_of_isSparseSubgaussianIsotropicMatrix hQ
  have hγ0 : 0 < γ := hQ.2.1
  have hγ1 : γ < 1 := hQ.2.2.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let Xu : Fin n → Ω → ℝ := fun j ω ↦ ∑ i : Fin k, u.ofLp i * Q ω i j
  let Xv : Fin n → Ω → ℝ := fun j ω ↦ ∑ i : Fin k, v.ofLp i * Q ω i j
  let Z : Fin n → Ω → ℝ := fun j ω ↦ Xu j ω * Xv j ω - u.ofLp ⬝ᵥ v.ofLp
  have hZ_indep : iIndepFun Z μ :=
    hQ.iIndepFun_cols
      (fun _ col ↦ (∑ i : Fin k, u.ofLp i * col i) * (∑ i : Fin k, v.ofLp i * col i) -
        u.ofLp ⬝ᵥ v.ofLp)
      fun _ ↦ by fun_prop
  have hXu_meas : ∀ j, AEStronglyMeasurable (Xu j) μ := fun j ↦
    (hasSubgaussianMGF_dot_col hQ hu j).aestronglyMeasurable
  have hXv_meas : ∀ j, AEStronglyMeasurable (Xv j) μ := fun j ↦
    (hasSubgaussianMGF_dot_col hQ hv j).aestronglyMeasurable
  have hZ_meas : ∀ j, AEStronglyMeasurable (Z j) μ := fun j ↦
    ((hXu_meas j).mul (hXv_meas j)).sub aestronglyMeasurable_const
  have hZ_mean : ∀ j, ∫ ω, Z j ω ∂μ = 0 := fun j ↦ by
    obtain ⟨hint_prod, hint_eq⟩ := integral_dot_col_mul hQ u v j
    change ∫ ω, (Xu j ω * Xv j ω - u.ofLp ⬝ᵥ v.ofLp) ∂μ = 0
    rw [integral_sub hint_prod (integrable_const _), hint_eq, integral_const, smul_eq_mul]
    simp [Measure.real]
  have huv_abs : |u.ofLp ⬝ᵥ v.ofLp| ≤ 1 := by
    have hin : @inner ℝ _ _ u v = u.ofLp ⬝ᵥ v.ofLp := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    have hcs := abs_real_inner_le_norm u v
    rw [hin, mem_sphere_zero_iff_norm.mp hu, mem_sphere_zero_iff_norm.mp hv, mul_one] at hcs
    exact hcs
  have hZ_norm : ∀ j, MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (Z j) μ ≤
      ENNReal.ofReal (8 * γ⁻¹) := fun j ↦ by
    have hprod_norm : MeasureTheory.eLuxemburgNorm (expPowerYoung 1)
        (fun ω ↦ Xu j ω * Xv j ω) μ ≤ ENNReal.ofReal (6 * γ⁻¹) := by
      refine (eLuxemburgNorm_expPowerYoung_one_mul_le (hXu_meas j) (hXv_meas j)).trans ?_
      refine (mul_le_mul' (eLuxemburgNorm_two_dot_col_le hQ hu j)
        (eLuxemburgNorm_two_dot_col_le hQ hv j)).trans_eq ?_
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt (by positivity)]
    have hconst_norm : MeasureTheory.eLuxemburgNorm (expPowerYoung 1)
        (fun _ : Ω ↦ -(u.ofLp ⬝ᵥ v.ofLp)) μ ≤ ENNReal.ofReal (2 * γ⁻¹) := by
      refine (eLuxemburgNorm_expPowerYoung_one_const (-(u.ofLp ⬝ᵥ v.ofLp))).trans ?_
      refine ENNReal.ofReal_le_ofReal ?_
      have hlog : 1 / Real.log 2 ≤ 2 := by
        rw [div_le_iff₀ (Real.log_pos one_lt_two)]
        linarith [Real.log_two_gt_d9]
      have hγ_inv : 1 ≤ γ⁻¹ := (one_le_inv₀ hγ0).mpr hγ1.le
      rw [abs_neg]
      calc |u.ofLp ⬝ᵥ v.ofLp| / Real.log 2
          = |u.ofLp ⬝ᵥ v.ofLp| * (1 / Real.log 2) := by ring
        _ ≤ 1 * 2 := mul_le_mul huv_abs hlog (by positivity) zero_le_one
        _ ≤ 2 * γ⁻¹ := by linarith
    have hZ_eq : Z j = (fun ω ↦ Xu j ω * Xv j ω) + (fun _ ↦ -(u.ofLp ⬝ᵥ v.ofLp)) := by
      ext ω; exact sub_eq_add_neg _ _
    rw [hZ_eq]
    refine (MeasureTheory.eLuxemburgNorm_add_le (isYoungFunction_expPowerYoung le_rfl)
      ((hXu_meas j).mul (hXv_meas j)) aestronglyMeasurable_const).trans ?_
    exact (add_le_add hprod_norm hconst_norm).trans_eq (by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring)
  set x : ℝ := (ε * γ / 384) ^ 2 * n
  have hx_pos : 0 < x := by positivity
  have hthresh : 12 * (8 * γ⁻¹) * (Real.sqrt (x / n) + x / n) ≤ ε / 2 := by
    have hxn : x / (n : ℝ) = (ε * γ / 384) ^ 2 := by
      dsimp only [x]; field_simp [hn_pos.ne']
    have hle1 : ε * γ / 384 ≤ 1 := by
      have hmul : ε * γ ≤ 1 := (mul_le_mul_of_nonneg_right hε1 hγ0.le).trans (by linarith)
      linarith
    have hsq_le : (ε * γ / 384) ^ 2 ≤ ε * γ / 384 := by
      nlinarith [show 0 ≤ ε * γ / 384 by positivity]
    have hsqrt_eq : Real.sqrt (x / n) = ε * γ / 384 := by
      rw [hxn, Real.sqrt_sq (by positivity)]
    rw [hsqrt_eq, hxn]
    have hsum : ε * γ / 384 + (ε * γ / 384) ^ 2 ≤ 2 * (ε * γ / 384) := by linarith
    calc 12 * (8 * γ⁻¹) * (ε * γ / 384 + (ε * γ / 384) ^ 2)
        ≤ 12 * (8 * γ⁻¹) * (2 * (ε * γ / 384)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ε / 2 := by field_simp [hγ0.ne']; ring
  have hsub : {ω | ε / 2 < |u.ofLp ⬝ᵥ (((n : ℝ)⁻¹ • (Q ω * (Q ω)ᵀ) - 1) *ᵥ v.ofLp)|} ⊆
      {ω | 12 * (8 * γ⁻¹) * (Real.sqrt (x / n) + x / n) < |(n : ℝ)⁻¹ * ∑ j : Fin n, Z j ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [← dotProduct_gram_sub_one hn (Q ω) u.ofLp v.ofLp]
    exact hthresh.trans_lt hω
  exact (measureReal_mono hsub).trans
    (bernstein_orliczPsi1_tail hn (by positivity) hx_pos hZ_indep hZ_meas hZ_mean hZ_norm)

/-- Repaired sparse sub-Gaussian spectral concentration for isotropic matrices `Q`:
for `0 ≤ ε ≤ 1`,
`‖n⁻¹ (Q Qᵀ) - I_k‖_2 ≤ ε` holds with probability at least
`1 - 2 * 81 ^ k * exp (-((ε * γ / 384) ^ 2 * n))`. -/
theorem lemma_subgaussian_spectral_bound_isotropic {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {k n : ℕ} {γ : ℝ} {Q : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hQ : IsSparseSubgaussianIsotropicMatrix μ k n γ Q) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) :
    1 - 2 * (81 : ℝ) ^ k * Real.exp (-((ε * γ / 384) ^ 2 * n)) ≤
      μ.real {ω | Matrix.spectralNorm ((n : ℝ)⁻¹ • (Q ω * (Q ω)ᵀ) - 1) ≤ ε} := by
  have := isProbabilityMeasure_of_isSparseSubgaussianIsotropicMatrix hQ
  have hk_pos : 0 < k := hQ.1
  by_cases hdeg : n = 0 ∨ ε = 0
  · have hexp_eq : Real.exp (-((ε * γ / 384) ^ 2 * n)) = 1 := by
      rcases hdeg with rfl | rfl <;> simp
    have h81_le : (81 : ℝ) ≤ (81 : ℝ) ^ k := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 81) hk_pos
    have hnonneg : 0 ≤ μ.real {ω | Matrix.spectralNorm ((n : ℝ)⁻¹ • (Q ω * (Q ω)ᵀ) - 1) ≤ ε} :=
      measureReal_nonneg
    rw [hexp_eq]
    linarith
  · push Not at hdeg
    have hn : 1 ≤ n := Nat.pos_of_ne_zero hdeg.1
    have hε_pos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hdeg.2)
    set η : ℝ≥0 := (1 / 4 : ℝ≥0)
    have hη_ne : η ≠ 0 := by norm_num [η]
    have hη_lt : η < (1 / 2 : ℝ≥0) := by norm_num [η]
    obtain ⟨N, hN_sub, hN_cov, hN_card⟩ := exists_finset_isCover_sphere_euclideanSpace k hη_ne
    rw [show (1 + 2 / (η : ℝ)) = 9 by norm_num [η]] at hN_card
    let B (ω : Ω) : Matrix (Fin k) (Fin k) ℝ := (n : ℝ)⁻¹ • (Q ω * (Q ω)ᵀ) - 1
    let G : Set Ω := ⋂ p ∈ N ×ˢ N, {ω | |p.1.ofLp ⬝ᵥ (B ω *ᵥ p.2.ofLp)| ≤ ε / 2}
    have h_aem_dot (p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :
        AEMeasurable (fun ω ↦ |p.1.ofLp ⬝ᵥ (B ω *ᵥ p.2.ofLp)|) μ := by
      have hfn_eq : (fun ω ↦ p.1.ofLp ⬝ᵥ (B ω *ᵥ p.2.ofLp)) =
          fun ω ↦ (n : ℝ)⁻¹ * ∑ j : Fin n,
            ((∑ i : Fin k, p.1.ofLp i * Q ω i j) * (∑ i : Fin k, p.2.ofLp i * Q ω i j) -
              p.1.ofLp ⬝ᵥ p.2.ofLp) := by
        ext ω
        exact dotProduct_gram_sub_one hn (Q ω) p.1.ofLp p.2.ofLp
      have hm : AEMeasurable (fun ω ↦ p.1.ofLp ⬝ᵥ (B ω *ᵥ p.2.ofLp)) μ := by
        rw [hfn_eq]
        refine (Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ ?_).const_mul _
        have hs1 := Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
          (aemeasurable_entry_of_isSparseSubgaussianIsotropicMatrix hQ i j).const_mul
            (p.1.ofLp i)
        have hs2 := Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
          (aemeasurable_entry_of_isSparseSubgaussianIsotropicMatrix hQ i j).const_mul
            (p.2.ofLp i)
        exact (hs1.mul hs2).sub aemeasurable_const
      exact continuous_abs.measurable.comp_aemeasurable hm
    have hG_meas : NullMeasurableSet G μ :=
      (N ×ˢ N).nullMeasurableSet_biInter fun p _ ↦
        (h_aem_dot p).nullMeasurable measurableSet_Iic
    have hG_sub : G ⊆ {ω | Matrix.spectralNorm (B ω) ≤ ε} := by
      intro ω hω
      simp only [G, Set.mem_iInter, Set.mem_ofPred_eq] at hω ⊢
      have hspec := spectralNorm_le_of_isCover_sphere (B ω) hη_lt (by positivity)
        (hN_sub.trans sphere_subset_closedBall) hN_cov hN_cov fun u hu v hv ↦
        hω (u, v) (Finset.mem_product.2 ⟨hu, hv⟩)
      refine hspec.trans_eq ?_
      dsimp only [η]
      norm_num
      ring
    have hGc : μ.real Gᶜ ≤ 2 * (81 : ℝ) ^ k * Real.exp (-((ε * γ / 384) ^ 2 * n)) := by
      rw [show Gᶜ = ⋃ p ∈ N ×ˢ N, {ω | ε / 2 < |p.1.ofLp ⬝ᵥ (B ω *ᵥ p.2.ofLp)|} by
        ext ω; simp [G]]
      have hterm : ∀ p ∈ N ×ˢ N,
          μ.real {ω | ε / 2 < |p.1.ofLp ⬝ᵥ (B ω *ᵥ p.2.ofLp)|} ≤
            2 * Real.exp (-((ε * γ / 384) ^ 2 * n)) := fun p hp ↦ by
        rcases Finset.mem_product.1 hp with ⟨hu, hv⟩
        exact pair_tail_le_of_isSparseSubgaussianIsotropicMatrix hQ hn hε_pos hε1
          (hN_sub hu) (hN_sub hv)
      calc μ.real (⋃ p ∈ N ×ˢ N, {ω | ε / 2 < |p.1.ofLp ⬝ᵥ (B ω *ᵥ p.2.ofLp)|})
          ≤ ∑ p ∈ N ×ˢ N, μ.real {ω | ε / 2 < |p.1.ofLp ⬝ᵥ (B ω *ᵥ p.2.ofLp)|} :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _p ∈ N ×ˢ N, (2 * Real.exp (-((ε * γ / 384) ^ 2 * n))) :=
            Finset.sum_le_sum hterm
        _ = ((N ×ˢ N).card : ℝ) * (2 * Real.exp (-((ε * γ / 384) ^ 2 * n))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (81 : ℝ) ^ k * (2 * Real.exp (-((ε * γ / 384) ^ 2 * n))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [Finset.card_product, Nat.cast_mul, show (81 : ℝ) ^ k = (9 : ℝ) ^ k * (9 : ℝ) ^ k by
              rw [← mul_pow]; norm_num]
            exact mul_le_mul hN_card hN_card (Nat.cast_nonneg _) (by positivity)
        _ = 2 * (81 : ℝ) ^ k * Real.exp (-((ε * γ / 384) ^ 2 * n)) := by ring
    have hG_prob : 1 - 2 * (81 : ℝ) ^ k * Real.exp (-((ε * γ / 384) ^ 2 * n)) ≤ μ.real G := by
      linarith [probReal_compl_eq_one_sub₀ hG_meas]
    exact hG_prob.trans (measureReal_mono hG_sub)

/-- Exponential-exponent form of sparse sub-Gaussian spectral concentration for isotropic matrices
`Q`: for `0 ≤ ε ≤ 1`,
`‖n⁻¹ (Q Qᵀ) - I_k‖_2 ≤ ε` holds with probability at least
`1 - 2 * exp (-((ε * γ / 384) ^ 2 * n - 5 * k))`. -/
theorem lemma_subgaussian_spectral_bound_isotropic_exp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {k n : ℕ} {γ : ℝ} {Q : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hQ : IsSparseSubgaussianIsotropicMatrix μ k n γ Q) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) :
    1 - 2 * Real.exp (-((ε * γ / 384) ^ 2 * n - 5 * k)) ≤
      μ.real {ω | Matrix.spectralNorm ((n : ℝ)⁻¹ • (Q ω * (Q ω)ᵀ) - 1) ≤ ε} := by
  have h81_exp : (81 : ℝ) ^ k ≤ Real.exp (5 * (k : ℝ)) := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h5 : (2.7 : ℝ) ^ 5 < Real.exp 5 := by
      simpa [← Real.exp_nat_mul] using pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : 5 ≠ 0)
    have hbase : (81 : ℝ) ≤ Real.exp 5 := by
      linarith [show (81 : ℝ) ≤ (2.7 : ℝ) ^ 5 by norm_num]
    calc (81 : ℝ) ^ k
        ≤ (Real.exp 5) ^ k := pow_le_pow_left₀ (by norm_num) hbase k
      _ = Real.exp (5 * (k : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hcomb : 2 * (81 : ℝ) ^ k * Real.exp (-((ε * γ / 384) ^ 2 * n)) ≤
      2 * Real.exp (-((ε * γ / 384) ^ 2 * n - 5 * k)) := by
    calc 2 * (81 : ℝ) ^ k * Real.exp (-((ε * γ / 384) ^ 2 * n))
        ≤ 2 * Real.exp (5 * (k : ℝ)) * Real.exp (-((ε * γ / 384) ^ 2 * n)) := by
          gcongr
      _ = 2 * Real.exp (-((ε * γ / 384) ^ 2 * n - 5 * k)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have hmain := lemma_subgaussian_spectral_bound_isotropic hQ hε0 hε1
  linarith

/-- Difference-of-squares threshold form of sparse sub-Gaussian spectral concentration for isotropic
matrices `Q`: under `√(5 * k) ≤ (ε * γ / 384) * √n` (`0 ≤ ε ≤ 1`),
`‖n⁻¹ (Q Qᵀ) - I_k‖_2 ≤ ε` holds with probability at least
`1 - 2 * exp (-((ε * γ / 384 * √n - √(5 * k)) ^ 2))`. -/
theorem lemma_subgaussian_spectral_bound_isotropic_diff_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {k n : ℕ} {γ : ℝ} {Q : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hQ : IsSparseSubgaussianIsotropicMatrix μ k n γ Q) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hκ : √(5 * (k : ℝ)) ≤ (ε * γ / 384) * √(n : ℝ)) :
    1 - 2 * Real.exp (-(((ε * γ / 384) * √(n : ℝ) - √(5 * (k : ℝ))) ^ 2)) ≤
      μ.real {ω | Matrix.spectralNorm ((n : ℝ)⁻¹ • (Q ω * (Q ω)ᵀ) - 1) ≤ ε} := by
  let a : ℝ := (ε * γ / 384) * √(n : ℝ)
  let b : ℝ := √(5 * (k : ℝ))
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hdiff_sq : (a - b) ^ 2 ≤ a ^ 2 - b ^ 2 := by
    have hrem : (a ^ 2 - b ^ 2) - (a - b) ^ 2 = 2 * b * (a - b) := by ring
    have hnn : 0 ≤ 2 * b * (a - b) := mul_nonneg (mul_nonneg zero_le_two hb0) (sub_nonneg.mpr hκ)
    linarith
  have ha_sq : a ^ 2 = (ε * γ / 384) ^ 2 * n := by
    dsimp only [a]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hb_sq : b ^ 2 = 5 * (k : ℝ) := Real.sq_sqrt (by positivity)
  rw [ha_sq, hb_sq] at hdiff_sq
  have hexp_mono : Real.exp (-((ε * γ / 384) ^ 2 * n - 5 * k)) ≤ Real.exp (-((a - b) ^ 2)) :=
    Real.exp_le_exp.mpr (neg_le_neg hdiff_sq)
  have hmain := lemma_subgaussian_spectral_bound_isotropic_exp hQ hε0 hε1
  linarith

private lemma projector_gram_eq_isotropic {k n : ℕ} (P : Matrix (Fin k) (Fin n) ℝ) :
    (n : ℝ)⁻¹ • ((√(k : ℝ) • P) * (√(k : ℝ) • P)ᵀ) - 1 =
      ((k : ℝ) / n) • (P * Pᵀ) - 1 := by
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, mul_assoc,
    Real.mul_self_sqrt (Nat.cast_nonneg k), div_eq_mul_inv, mul_comm (k : ℝ) (n : ℝ)⁻¹]

/-- Repaired sparse sub-Gaussian spectral concentration for normalized projectors `P`:
for `0 ≤ ε ≤ 1`,
`‖(k / n) (P Pᵀ) - I_k‖_2 ≤ ε` holds with probability at least
`1 - 2 * 81 ^ k * exp (-((ε * γ / 384) ^ 2 * n))`. -/
theorem lemma_subgaussian_spectral_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k n : ℕ} {γ : ℝ} {P : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hP : IsSparseSubgaussianProjector μ k n γ P) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    1 - 2 * (81 : ℝ) ^ k * Real.exp (-((ε * γ / 384) ^ 2 * n)) ≤
      μ.real {ω | Matrix.spectralNorm (((k : ℝ) / n) • (P ω * (P ω)ᵀ) - 1) ≤ ε} := by
  have h := lemma_subgaussian_spectral_bound_isotropic hP.mul_sqrt_isotropic hε0 hε1
  simp only [projector_gram_eq_isotropic] at h
  exact h

/-- Exponential-exponent form of sparse sub-Gaussian spectral concentration for normalized
projectors `P`: for `0 ≤ ε ≤ 1`,
`‖(k / n) (P Pᵀ) - I_k‖_2 ≤ ε` holds with probability at least
`1 - 2 * exp (-((ε * γ / 384) ^ 2 * n - 5 * k))`. -/
theorem lemma_subgaussian_spectral_bound_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k n : ℕ} {γ : ℝ} {P : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hP : IsSparseSubgaussianProjector μ k n γ P) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    1 - 2 * Real.exp (-((ε * γ / 384) ^ 2 * n - 5 * k)) ≤
      μ.real {ω | Matrix.spectralNorm (((k : ℝ) / n) • (P ω * (P ω)ᵀ) - 1) ≤ ε} := by
  have h := lemma_subgaussian_spectral_bound_isotropic_exp hP.mul_sqrt_isotropic hε0 hε1
  simp only [projector_gram_eq_isotropic] at h
  exact h

/-- Difference-of-squares threshold form of sparse sub-Gaussian spectral concentration for
normalized projectors `P`: under `√(5 * k) ≤ (ε * γ / 384) * √n` (`0 ≤ ε ≤ 1`),
`‖(k / n) (P Pᵀ) - I_k‖_2 ≤ ε` holds with probability at least
`1 - 2 * exp (-((ε * γ / 384 * √n - √(5 * k)) ^ 2))`. -/
theorem lemma_subgaussian_spectral_bound_diff_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k n : ℕ} {γ : ℝ} {P : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hP : IsSparseSubgaussianProjector μ k n γ P) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hκ : √(5 * (k : ℝ)) ≤ (ε * γ / 384) * √(n : ℝ)) :
    1 - 2 * Real.exp (-(((ε * γ / 384) * √(n : ℝ) - √(5 * (k : ℝ))) ^ 2)) ≤
      μ.real {ω | Matrix.spectralNorm (((k : ℝ) / n) • (P ω * (P ω)ᵀ) - 1) ≤ ε} := by
  have h := lemma_subgaussian_spectral_bound_isotropic_diff_sq
    hP.mul_sqrt_isotropic hε0 hε1 hκ
  simp only [projector_gram_eq_isotropic] at h
  exact h

end SpectralConcentration

end Papers.arxiv_2406_14249
