module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingru Li, Zhi-Quan Luo, "Prior-dependent
   analysis of posterior sampling reinforcement learning with function approximation",
   arXiv:2403.11175 (v1), https://arxiv.org/abs/2403.11175v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.ConditionalCovariance
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Conditional Matrix Expectation and Posterior Variance Reduction

This module formalizes entrywise conditional expectation of matrix-valued random variables
(`condExpMatrix`) and the general-prior, general-noise posterior variance reduction inequality
in the Loewner order, proved in Lean with standard axioms.

## Main declarations

- `condExpMatrix`, `condExpMatrix_def`, `condExpMatrix_apply`, `measurable_condExpMatrix`,
  `isHermitian_condExpMatrix`, `isHermitian_condExpMatrix_ae`, `posSemidef_condExpMatrix_ae`,
  `condExpMatrix_mono_ae`, `integral_condExpMatrix_apply`, `integral_condExpMatrix`.
- `posSemidef_inv_sub_inv_of_posDef`, `posteriorVarianceReduction`,
  `posteriorVarianceReduction_of_upperBound`, `posteriorVarianceReduction_inv`.

## Source correspondence

- `appendix/tech_proof.tex`:
   (`posteriorVarianceReduction`),
   (`posteriorVarianceReduction_of_upperBound`,
  `posteriorVarianceReduction_inv`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2403_11175

open Filter MeasureTheory ProbabilityTheory Matrix WithLp
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

section CondExpMatrix

variable {Ω ι κ : Type*} {m₀ : MeasurableSpace Ω}

/-- Entrywise conditional expectation of a matrix-valued random variable `M` given `m`. -/
def condExpMatrix (μ : Measure[m₀] Ω) (m : MeasurableSpace Ω) (M : Ω → Matrix ι κ ℝ) :
    Ω → Matrix ι κ ℝ :=
  fun ω i j ↦ μ[fun ω' ↦ M ω' i j | m] ω

theorem condExpMatrix_def (μ : Measure[m₀] Ω) (m : MeasurableSpace Ω) (M : Ω → Matrix ι κ ℝ) :
    condExpMatrix μ m M = fun ω i j ↦ μ[fun ω' ↦ M ω' i j | m] ω := rfl

@[simp, grind =]
theorem condExpMatrix_apply (μ : Measure[m₀] Ω) (m : MeasurableSpace Ω) (M : Ω → Matrix ι κ ℝ)
    (ω : Ω) (i : ι) (j : κ) :
    condExpMatrix μ m M ω i j = μ[fun ω' ↦ M ω' i j | m] ω := rfl

/-- The conditional matrix expectation `condExpMatrix μ m M` is `m`-measurable. -/
theorem measurable_condExpMatrix (μ : Measure[m₀] Ω) (m : MeasurableSpace Ω)
    (M : Ω → Matrix ι κ ℝ) :
    Measurable[m] (condExpMatrix μ m M) :=
  Measurable.of_eval_matrix _ fun _ _ ↦ (stronglyMeasurable_condExp (m := m)).measurable

/-- Pointwise Hermitian (symmetric) matrices have a pointwise Hermitian conditional expectation. -/
theorem isHermitian_condExpMatrix (μ : Measure[m₀] Ω) (m : MeasurableSpace Ω)
    {M : Ω → Matrix ι ι ℝ} (hM : ∀ ω', (M ω').IsHermitian) (ω : Ω) :
    (condExpMatrix μ m M ω).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext j i
  simp only [Matrix.transpose_apply, condExpMatrix_apply]
  have hij : (fun ω' ↦ M ω' i j) = (fun ω' ↦ M ω' j i) :=
    funext fun ω' ↦ congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp (hM ω')) j) i
  rw [hij]

/-- Almost-everywhere Hermitian matrices have an almost-everywhere Hermitian conditional
expectation. -/
theorem isHermitian_condExpMatrix_ae [Finite ι] {μ : Measure[m₀] Ω} {m : MeasurableSpace Ω}
    {M : Ω → Matrix ι ι ℝ} (hM : ∀ᵐ ω' ∂μ, (M ω').IsHermitian) :
    ∀ᵐ ω ∂μ, (condExpMatrix μ m M ω).IsHermitian := by
  have := Fintype.ofFinite ι
  have hij : ∀ p : ι × ι, μ[fun ω' ↦ M ω' p.1 p.2 | m] =ᵐ[μ] μ[fun ω' ↦ M ω' p.2 p.1 | m] :=
    fun p ↦ condExp_congr_ae <| hM.mono fun ω' hω' ↦
      congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp hω') p.2) p.1
  filter_upwards [ae_all_iff.mpr hij] with ω hω
  rw [Matrix.isHermitian_iff_isSymm]
  ext j i
  exact hω (i, j)

private lemma condExp_sum {α : Type*} [Fintype α] {μ : Measure[m₀] Ω}
    {m : MeasurableSpace Ω} (f : α → Ω → ℝ) (hf : ∀ a, Integrable (f a) μ) :
    μ[fun ω ↦ ∑ a, f a ω | m] =ᵐ[μ] fun ω ↦ ∑ a, μ[f a | m] ω := by
  have hsum : (fun ω ↦ ∑ a, f a ω) = ∑ a : α, f a := by ext ω; simp
  rw [hsum]
  filter_upwards [condExp_finsetSum (μ := μ) (m := m) (s := Finset.univ) (f := f)
    fun a _ ↦ hf a] with ω hω
  rw [hω]; simp only [Finset.sum_apply]

private lemma condExp_sum_smul {α : Type*} [Fintype α] {μ : Measure[m₀] Ω}
    {m : MeasurableSpace Ω} (c : α → ℝ) (f : α → Ω → ℝ) (hf : ∀ a, Integrable (f a) μ) :
    μ[fun ω ↦ ∑ a, c a * f a ω | m] =ᵐ[μ] fun ω ↦ ∑ a, c a * μ[f a | m] ω := by
  have hce_smul (a : α) := condExp_smul (μ := μ) (c a) (f a) m
  filter_upwards [condExp_sum (fun a ω ↦ c a * f a ω) fun a ↦ (hf a).const_mul (c a),
    ae_all_iff.mpr hce_smul] with ω h1 h2
  rw [h1]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have ha := h2 a
  simp only [Pi.smul_apply, smul_eq_mul] at ha
  exact ha

private lemma posSemidef_of_rat_nonneg [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hq : ∀ q : ι → ℚ, 0 ≤ (fun i ↦ (q i : ℝ)) ⬝ᵥ A *ᵥ (fun i ↦ (q i : ℝ))) : A.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA fun x ↦ ?_
  simp only [star_trivial]
  have hclosed : IsClosed {v : ι → ℝ | 0 ≤ v ⬝ᵥ A *ᵥ v} :=
    isClosed_le continuous_const (by simp only [dotProduct, Matrix.mulVec]; fun_prop)
  exact (hclosed.closure_subset_iff.mpr (by rintro _ ⟨q, rfl⟩; exact hq q))
    ((DenseRange.piMap fun _ ↦ Rat.denseRange_cast) x)

/-- Conditional expectation preserves almost-sure positive semidefiniteness for entrywise
integrable matrix-valued random variables. -/
theorem posSemidef_condExpMatrix_ae [Finite ι] {μ : Measure[m₀] Ω} {m : MeasurableSpace Ω}
    {M : Ω → Matrix ι ι ℝ} (hM_psd : ∀ᵐ ω ∂μ, (M ω).PosSemidef)
    (hM_int : ∀ i j, Integrable (fun ω ↦ M ω i j) μ) :
    ∀ᵐ ω ∂μ, (condExpMatrix μ m M ω).PosSemidef := by
  have := Fintype.ofFinite ι
  have hherm := isHermitian_condExpMatrix_ae (m := m) (hM_psd.mono fun _ h ↦ h.isHermitian)
  have hrat : ∀ q : ι → ℚ, ∀ᵐ ω ∂μ,
      0 ≤ (fun i ↦ (q i : ℝ)) ⬝ᵥ condExpMatrix μ m M ω *ᵥ (fun i ↦ (q i : ℝ)) := fun q ↦ by
    set v : ι → ℝ := fun i ↦ (q i : ℝ)
    have hsum_fn : (fun ω' ↦ v ⬝ᵥ M ω' *ᵥ v) =
        fun ω' ↦ ∑ p : ι × ι, (v p.1 * v p.2) * M ω' p.1 p.2 := by
      funext ω'
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hnn : ∀ᵐ ω ∂μ, 0 ≤ μ[fun ω' ↦ v ⬝ᵥ M ω' *ᵥ v | m] ω :=
      condExp_nonneg <| hM_psd.mono fun ω' hω' ↦ by
        simpa only [Pi.zero_apply, star_trivial] using hω'.dotProduct_mulVec_nonneg v
    have hlin := condExp_sum_smul (m := m) (fun p : ι × ι ↦ v p.1 * v p.2)
      (fun p ω' ↦ M ω' p.1 p.2) fun p ↦ hM_int p.1 p.2
    filter_upwards [hnn, hlin] with ω hω_nn hω_lin
    rw [hsum_fn, hω_lin] at hω_nn
    simp only [Fintype.sum_prod_type] at hω_nn
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine hω_nn.trans_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [condExpMatrix_apply]; ring
  filter_upwards [hherm, ae_all_iff.mpr hrat] with ω hω_herm hω_rat
  exact posSemidef_of_rat_nonneg hω_herm hω_rat

/-- Conditional matrix expectation is monotone in the Loewner order. -/
theorem condExpMatrix_mono_ae [Finite ι] {μ : Measure[m₀] Ω} {m : MeasurableSpace Ω}
    {A B : Ω → Matrix ι ι ℝ} (hA_int : ∀ i j, Integrable (fun ω ↦ A ω i j) μ)
    (hB_int : ∀ i j, Integrable (fun ω ↦ B ω i j) μ) (hAB : ∀ᵐ ω ∂μ, A ω ≤ B ω) :
    ∀ᵐ ω ∂μ, condExpMatrix μ m A ω ≤ condExpMatrix μ m B ω := by
  have := Fintype.ofFinite ι
  have hdiff_psd := posSemidef_condExpMatrix_ae (m := m)
    (hAB.mono fun _ h ↦ Matrix.le_iff.mp h) (fun i j ↦ (hB_int i j).sub (hA_int i j))
  have hsub : ∀ p : ι × ι,
      μ[fun ω' ↦ B ω' p.1 p.2 - A ω' p.1 p.2 | m] =ᵐ[μ]
        μ[fun ω' ↦ B ω' p.1 p.2 | m] - μ[fun ω' ↦ A ω' p.1 p.2 | m] :=
    fun p ↦ condExp_sub (hB_int p.1 p.2) (hA_int p.1 p.2) m
  filter_upwards [hdiff_psd, ae_all_iff.mpr hsub] with ω hω_psd hω_sub
  rw [Matrix.le_iff]
  convert hω_psd using 1
  ext i j
  exact (hω_sub (i, j)).symm

/-- Entrywise expectation of `condExpMatrix` equals the entrywise expectation of `M`. -/
theorem integral_condExpMatrix_apply {m : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)] (M : Ω → Matrix ι κ ℝ) (i : ι) (j : κ) :
    ∫ ω, condExpMatrix μ m M ω i j ∂μ = ∫ ω, M ω i j ∂μ :=
  integral_condExp hm

/-- Matrix-valued expectation of `condExpMatrix` equals the expectation of `M`. -/
theorem integral_condExpMatrix {m : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)] (M : Ω → Matrix ι κ ℝ) :
    Matrix.of (fun i j ↦ ∫ ω, condExpMatrix μ m M ω i j ∂μ) =
      Matrix.of (fun i j ↦ ∫ ω, M ω i j ∂μ) := by
  ext i j
  exact integral_condExp hm

/-- Loewner antitonicity of matrix inversion on positive-definite matrices:
`0 < B ≤ A → A⁻¹ ≤ B⁻¹`. -/
theorem posSemidef_inv_sub_inv_of_posDef [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hB : B.PosDef) (hBA : B ≤ A) : A⁻¹ ≤ B⁻¹ := by
  have hAB : (A - B).PosSemidef := Matrix.le_iff.mp hBA
  have hA : A.PosDef := by simpa only [add_sub_cancel] using hB.add_posSemidef hAB
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have hA_inv : A⁻¹ * A = 1 := nonsing_inv_mul A hAdet
  have hAA_inv : A * A⁻¹ = 1 := mul_nonsing_inv A hAdet
  have hB_inv : B⁻¹ * B = 1 := nonsing_inv_mul B hBdet
  have hBB_inv : B * B⁻¹ = 1 := mul_nonsing_inv B hBdet
  have hA_symm : (A⁻¹)ᴴ = A⁻¹ := hA.inv.isHermitian.eq
  have hB_symm : (B⁻¹)ᴴ = B⁻¹ := hB.inv.isHermitian.eq
  have hAB_symm : (A - B)ᴴ = A - B := hAB.isHermitian.eq
  let M : Matrix ι ι ℝ := B⁻¹ * (A - B) * A⁻¹
  have hM_conj : Mᴴ = A⁻¹ * (A - B) * B⁻¹ := by
    simp only [M, conjTranspose_mul, hA_symm, hB_symm, hAB_symm, Matrix.mul_assoc]
  have hterm1 : ((A⁻¹)ᴴ * (A - B) * A⁻¹).PosSemidef := hAB.conjTranspose_mul_mul_same A⁻¹
  have hterm2 : (Mᴴ * B * M).PosSemidef := hB.posSemidef.conjTranspose_mul_mul_same M
  have hid : B⁻¹ - A⁻¹ = (A⁻¹)ᴴ * (A - B) * A⁻¹ + Mᴴ * B * M := by
    rw [hA_symm, hM_conj]
    have hmid : (A - B) + (A - B) * B⁻¹ * (A - B) = A * B⁻¹ * A - A := by
      calc (A - B) + (A - B) * B⁻¹ * (A - B)
          = (A - B) + (A * B⁻¹ - B * B⁻¹) * (A - B) := by rw [Matrix.sub_mul]
        _ = (A - B) + (A * B⁻¹ - 1) * (A - B) := by rw [hBB_inv]
        _ = A * B⁻¹ * (A - B) := by rw [Matrix.sub_mul, Matrix.one_mul]; abel
        _ = A * B⁻¹ * A - A * B⁻¹ * B := Matrix.mul_sub (A * B⁻¹) A B
        _ = A * B⁻¹ * A - A * (B⁻¹ * B) := by rw [Matrix.mul_assoc A B⁻¹ B]
        _ = A * B⁻¹ * A - A := by rw [hB_inv, Matrix.mul_one]
    calc B⁻¹ - A⁻¹
        = (A⁻¹ * A) * B⁻¹ * (A * A⁻¹) - A⁻¹ * (A * A⁻¹) := by
          rw [hA_inv, hAA_inv, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
      _ = A⁻¹ * (A * B⁻¹ * A - A) * A⁻¹ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = A⁻¹ * ((A - B) + (A - B) * B⁻¹ * (A - B)) * A⁻¹ := by rw [hmid]
      _ = A⁻¹ * (A - B) * A⁻¹ + A⁻¹ * (A - B) * B⁻¹ * B * (B⁻¹ * (A - B) * A⁻¹) := by
          have hBB : A⁻¹ * (A - B) * B⁻¹ * B = A⁻¹ * (A - B) := by
            rw [Matrix.mul_assoc (A⁻¹ * (A - B)) B⁻¹ B, hB_inv, Matrix.mul_one]
          rw [hBB, Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
  rw [Matrix.le_iff, hid]
  exact hterm1.add hterm2

private lemma mul_vecMulVec_mul_eq_zero {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℝ} {x : Fin d → ℝ}
    (h0 : Γ *ᵥ x = 0) :
    Γ * Matrix.vecMulVec x x * Γ = 0 := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.zero_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  have hi0 : ∑ k, Γ i k * x k = 0 := congrFun h0 i
  have hfac : ∑ k, Γ i k * (x k * x l) * Γ l j =
      (∑ k, Γ i k * x k) * (x l * Γ l j) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfac, hi0, zero_mul]

private lemma memLp_coord_eucl {d : ℕ} {μ : Measure[m₀] Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 μ) (i : Fin d) :
    MemLp (fun ω ↦ X ω i) 2 μ := by
  simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hX

private lemma memLp_dotProduct_const {d : ℕ} {μ : Measure[m₀] Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 μ) (v : Fin d → ℝ) :
    MemLp (fun ω ↦ v ⬝ᵥ (X ω).ofLp) 2 μ := by
  have h := (innerSL ℝ (toLp 2 v)).comp_memLp' hX
  rwa [show (⇑(innerSL ℝ (toLp 2 v)) ∘ X) = fun ω ↦ v ⬝ᵥ (X ω).ofLp from
    funext fun ω ↦ by simp [PiLp.inner_apply, dotProduct, mul_comm]] at h

private lemma condExp_coord_eucl_ae {d : ℕ} {μ : Measure[m₀] Ω} [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 μ) (i : Fin d) :
    (fun ω ↦ μ[X | m] ω i) =ᵐ[μ] μ[fun z ↦ X z i | m] :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp_condExp_comm (m := m) (hX.integrable one_le_two)

private lemma condVar_dotProduct_ae_eq {d : ℕ} {μ : Measure[m₀] Ω} [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} {θ : Ω → EuclideanSpace ℝ (Fin d)} (hθ : MemLp θ 2 μ)
    (v : Fin d → ℝ) :
    Var[fun ω ↦ v ⬝ᵥ (θ ω).ofLp; μ | m] =ᵐ[μ]
      fun ω ↦ v ⬝ᵥ condCovMatrix μ m θ θ ω *ᵥ v := by
  let r : Fin d → Ω → ℝ := fun i ω ↦ θ ω i - μ[fun z ↦ θ z i | m] ω
  have hres (i : Fin d) : MemLp (r i) 2 μ :=
    (memLp_coord_eucl hθ i).sub ((memLp_coord_eucl hθ i).condExp one_le_two)
  have hlin : μ[fun ω ↦ v ⬝ᵥ (θ ω).ofLp | m] =ᵐ[μ] fun ω ↦ ∑ i, v i * μ[fun z ↦ θ z i | m] ω := by
    have hsum : (fun ω ↦ v ⬝ᵥ (θ ω).ofLp) = fun ω ↦ ∑ i : Fin d, v i * θ ω i := rfl
    rw [hsum]
    exact condExp_sum_smul v (fun i ω ↦ θ ω i) fun i ↦ (memLp_coord_eucl hθ i).integrable one_le_two
  have hsq_ae : ((fun ω ↦ v ⬝ᵥ (θ ω).ofLp) - μ[fun ω ↦ v ⬝ᵥ (θ ω).ofLp | m]) ^ 2 =ᵐ[μ]
      fun ω ↦ ∑ p : Fin d × Fin d, (v p.1 * v p.2) * (r p.1 ω * r p.2 ω) := by
    filter_upwards [hlin] with ω hω
    simp only [Pi.pow_apply, Pi.sub_apply, hω, Fintype.sum_prod_type]
    have hdiff : v ⬝ᵥ (θ ω).ofLp - ∑ i, v i * μ[fun z ↦ θ z i | m] ω = ∑ i, v i * r i ω := by
      simp only [dotProduct, r, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdiff, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hce_sum := condExp_sum_smul (m := m) (fun p : Fin d × Fin d ↦ v p.1 * v p.2)
    (fun p ω ↦ r p.1 ω * r p.2 ω) fun p ↦ (hres p.1).integrable_mul (hres p.2)
  have hsq_eq : ((fun ω ↦ v ⬝ᵥ (θ ω).ofLp) - μ[fun ω ↦ v ⬝ᵥ (θ ω).ofLp | m]) *
      ((fun ω ↦ v ⬝ᵥ (θ ω).ofLp) - μ[fun ω ↦ v ⬝ᵥ (θ ω).ofLp | m]) =
      ((fun ω ↦ v ⬝ᵥ (θ ω).ofLp) - μ[fun ω ↦ v ⬝ᵥ (θ ω).ofLp | m]) ^ 2 := (sq _).symm
  rw [← condCov_self, condCov_def, hsq_eq]
  filter_upwards [condExp_congr_ae hsq_ae, hce_sum] with ω h1 h2
  rw [h1, h2]
  simp only [Fintype.sum_prod_type, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [condCovMatrix_apply]; ring

private lemma condExp_dotProduct_condExpMatrix_ae {d : ℕ} {μ : Measure[m₀] Ω}
    {m : MeasurableSpace Ω} {M : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hM_int : ∀ i j, Integrable (fun ω ↦ M ω i j) μ) (v : Fin d → ℝ) :
    μ[fun ω ↦ v ⬝ᵥ M ω *ᵥ v | m] =ᵐ[μ] fun ω ↦ v ⬝ᵥ condExpMatrix μ m M ω *ᵥ v := by
  have hsum_fn : (fun ω' ↦ v ⬝ᵥ M ω' *ᵥ v) =
      fun ω' ↦ ∑ p : Fin d × Fin d, (v p.1 * v p.2) * M ω' p.1 p.2 := by
    funext ω'
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_fn]
  filter_upwards [condExp_sum_smul (m := m) (fun p : Fin d × Fin d ↦ v p.1 * v p.2)
    (fun p ω' ↦ M ω' p.1 p.2) fun p ↦ hM_int p.1 p.2] with ω hω
  rw [hω]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [condExpMatrix_apply]; ring

private lemma condExp_inner_of_measurable_right {d : ℕ} {μ : Measure[m₀] Ω} [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} {θ X : Ω → EuclideanSpace ℝ (Fin d)}
    (hθ : MemLp θ 2 μ) (hX_meas : Measurable[m] X) (hX : MemLp X 2 μ) :
    μ[fun ω ↦ ⟪θ ω, X ω⟫_ℝ | m] =ᵐ[μ] fun ω ↦ ⟪μ[θ | m] ω, X ω⟫_ℝ := by
  have hint (i : Fin d) : Integrable (fun ω ↦ X ω i * θ ω i) μ :=
    (memLp_coord_eucl hX i).integrable_mul (memLp_coord_eucl hθ i)
  have hsum : (fun ω ↦ ⟪θ ω, X ω⟫_ℝ) = fun ω ↦ ∑ i : Fin d, X ω i * θ ω i := by
    ext ω; simp [PiLp.inner_apply, mul_comm]
  rw [hsum]
  have hce_mul (i : Fin d) := condExp_mul_of_stronglyMeasurable_left (m := m)
    ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp hX_meas).stronglyMeasurable
    (hint i) ((memLp_coord_eucl hθ i).integrable one_le_two)
  filter_upwards [condExp_sum (fun i ω ↦ X ω i * θ ω i) hint, ae_all_iff.mpr hce_mul,
    ae_all_iff.mpr fun i ↦ condExp_coord_eucl_ae (m := m) hθ i] with ω h1 h2 h3
  rw [h1]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h2i : μ[fun ω ↦ X ω i * θ ω i | m] ω = X ω i * μ[fun ω ↦ θ ω i | m] ω := h2 i
  rw [h2i, ← h3 i]

private lemma condExp_indicator_mul {μ : Measure[m₀] Ω} {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {s : Set Ω} (hs : MeasurableSet[m] s) {g : Ω → ℝ} (hg : Integrable g μ) :
    (fun ω ↦ s.indicator (1 : Ω → ℝ) ω * μ[g | m] ω) =ᵐ[μ]
      μ[fun ω ↦ s.indicator (1 : Ω → ℝ) ω * g ω | m] := by
  let ind : Ω → ℝ := s.indicator 1
  have hind_sm : StronglyMeasurable[m] ind :=
    (stronglyMeasurable_const (b := (1 : ℝ))).indicator hs
  have hind_bdd : ∀ ω, |ind ω| ≤ 1 := fun ω ↦ by
    by_cases hω : ω ∈ s <;> simp [ind, hω]
  have hint_ind : Integrable (fun ω ↦ ind ω * g ω) μ :=
    hg.norm.mono' ((hind_sm.mono hm).aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hind_bdd ω))
  exact (condExp_mul_of_stronglyMeasurable_left hind_sm hint_ind hg).symm

private lemma condExp_pullOut_inner_residual {d : ℕ} {μ : Measure[m₀] Ω} [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) {θ X : Ω → EuclideanSpace ℝ (Fin d)}
    (hθ : MemLp θ 2 μ) (hX_meas : Measurable[m] X) (hX : MemLp X 2 μ)
    (hθX : MemLp (fun ω ↦ ⟪θ ω, X ω⟫_ℝ) 2 μ) :
    let θ' : Ω → EuclideanSpace ℝ (Fin d) := θ - μ[θ | m]
    let Γ : Ω → Matrix (Fin d) (Fin d) ℝ := condCovMatrix μ m θ θ
    (∀ v : Fin d → ℝ,
      μ[fun ω ↦ (v ⬝ᵥ (θ' ω).ofLp) * ⟪θ' ω, X ω⟫_ℝ | m] =ᵐ[μ]
        fun ω ↦ (X ω).ofLp ⬝ᵥ (Γ ω *ᵥ v)) ∧
    (μ[fun ω ↦ ⟪θ' ω, X ω⟫_ℝ ^ 2 | m] =ᵐ[μ]
      fun ω ↦ (X ω).ofLp ⬝ᵥ (Γ ω *ᵥ (X ω).ofLp)) ∧
    (∀ i : Fin d,
      μ[fun ω ↦ θ' ω i * ⟪θ' ω, X ω⟫_ℝ | m] =ᵐ[μ]
        fun ω ↦ (Γ ω *ᵥ (X ω).ofLp) i) := by
  intro θ' Γ
  have hθ' : MemLp θ' 2 μ := hθ.sub (hθ.condExp one_le_two)
  have hθ'X : MemLp (fun ω ↦ ⟪θ' ω, X ω⟫_ℝ) 2 μ := by
    have hmean : MemLp (fun ω ↦ ⟪μ[θ | m] ω, X ω⟫_ℝ) 2 μ :=
      (hθX.condExp (m := m) one_le_two).ae_eq (condExp_inner_of_measurable_right hθ hX_meas hX)
    have hsub : (fun ω ↦ ⟪θ' ω, X ω⟫_ℝ) = (fun ω ↦ ⟪θ ω, X ω⟫_ℝ) - fun ω ↦ ⟪μ[θ | m] ω, X ω⟫_ℝ := by
      ext ω; simp [θ', inner_sub_left]
    rw [hsub]; exact hθX.sub hmean
  have hΓ_eq (i j : Fin d) : μ[fun ω ↦ θ' ω i * θ' ω j | m] =ᵐ[μ] fun ω ↦ Γ ω i j := by
    refine condExp_congr_ae ?_
    filter_upwards [condExp_coord_eucl_ae (m := m) hθ i,
      condExp_coord_eucl_ae (m := m) hθ j] with ω hi hj
    simp [θ', hi, hj]
  let B : ℕ → Set Ω := fun n ↦ {ω | ‖X ω‖ ≤ (n : ℝ)}
  have hB_meas (n : ℕ) : MeasurableSet[m] (B n) :=
    measurableSet_le hX_meas.norm measurable_const
  have htrunc (n : ℕ) :
      let ind : Ω → ℝ := (B n).indicator 1
      let Xn : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ind ω • X ω
      (μ[fun ω ↦ ⟪θ' ω, Xn ω⟫_ℝ ^ 2 | m] =ᵐ[μ]
        fun ω ↦ (Xn ω).ofLp ⬝ᵥ (Γ ω *ᵥ (Xn ω).ofLp)) ∧
      (∀ i : Fin d,
        μ[fun ω ↦ θ' ω i * ⟪θ' ω, Xn ω⟫_ℝ | m] =ᵐ[μ]
          fun ω ↦ (Γ ω *ᵥ (Xn ω).ofLp) i) := by
    intro ind Xn
    have hind_sm : StronglyMeasurable[m] ind :=
      (stronglyMeasurable_const (b := (1 : ℝ))).indicator (hB_meas n)
    have hXn_sm : StronglyMeasurable[m] Xn := hind_sm.smul hX_meas.stronglyMeasurable
    have hXn_coord_sm (j : Fin d) : StronglyMeasurable[m] (fun ω ↦ Xn ω j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_stronglyMeasurable hXn_sm
    have hXn_coord_bdd (j : Fin d) (ω : Ω) : |Xn ω j| ≤ n := by
      have h1 : |Xn ω j| ≤ ‖Xn ω‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (Xn ω) j
      refine h1.trans ?_
      by_cases hω : ω ∈ B n
      · simp only [Xn, ind, Set.indicator_of_mem hω, Pi.one_apply, one_smul]; exact hω
      · simp [Xn, ind, Set.indicator_of_notMem hω]
    have hint1 (i j : Fin d) : Integrable (fun ω ↦ Xn ω j * (θ' ω i * θ' ω j)) μ := by
      refine (((memLp_coord_eucl hθ' i).integrable_mul (memLp_coord_eucl hθ' j)).norm.const_mul
        (n : ℝ)).mono' ?_ ?_
      · exact ((hXn_coord_sm j).mono hm).aestronglyMeasurable.mul
          (((memLp_coord_eucl hθ' i).aestronglyMeasurable).mul
            ((memLp_coord_eucl hθ' j).aestronglyMeasurable))
      · filter_upwards with ω
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hXn_coord_bdd j ω) (abs_nonneg _)
    have hint2 (i j : Fin d) :
        Integrable (fun ω ↦ (Xn ω i * Xn ω j) * (θ' ω i * θ' ω j)) μ := by
      refine (((memLp_coord_eucl hθ' i).integrable_mul (memLp_coord_eucl hθ' j)).norm.const_mul
        ((n : ℝ) * (n : ℝ))).mono' ?_ ?_
      · exact (((hXn_coord_sm i).mul (hXn_coord_sm j)).mono hm).aestronglyMeasurable.mul
          (((memLp_coord_eucl hθ' i).aestronglyMeasurable).mul
            ((memLp_coord_eucl hθ' j).aestronglyMeasurable))
      · filter_upwards with ω
        rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hXn_coord_bdd i ω) (hXn_coord_bdd j ω) (abs_nonneg _) (Nat.cast_nonneg n))
          (abs_nonneg _)
    have hcore (i j : Fin d) :
        μ[fun ω ↦ Xn ω j * (θ' ω i * θ' ω j) | m] =ᵐ[μ] fun ω ↦ Xn ω j * Γ ω i j := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (hXn_coord_sm j) (hint1 i j)
        ((memLp_coord_eucl hθ' i).integrable_mul (memLp_coord_eucl hθ' j)),
        hΓ_eq i j] with ω h1 h2
      have h1' : μ[fun ω ↦ Xn ω j * (θ' ω i * θ' ω j) | m] ω =
          Xn ω j * μ[fun ω ↦ θ' ω i * θ' ω j | m] ω := h1
      rw [h1', h2]
    refine ⟨?_, fun i ↦ ?_⟩
    · have hexp : (fun ω ↦ ⟪θ' ω, Xn ω⟫_ℝ ^ 2) =
          fun ω ↦ ∑ p : Fin d × Fin d, (Xn ω p.1 * Xn ω p.2) * (θ' ω p.1 * θ' ω p.2) := by
        ext ω
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type, sq,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hexp]
      have hce_sum := condExp_sum (m := m)
        (fun p : Fin d × Fin d ↦ fun ω ↦ (Xn ω p.1 * Xn ω p.2) * (θ' ω p.1 * θ' ω p.2))
        fun p ↦ hint2 p.1 p.2
      have hce_mul (p : Fin d × Fin d) := condExp_mul_of_stronglyMeasurable_left
        ((hXn_coord_sm p.1).mul (hXn_coord_sm p.2)) (hint2 p.1 p.2)
        ((memLp_coord_eucl hθ' p.1).integrable_mul (memLp_coord_eucl hθ' p.2))
      filter_upwards [hce_sum, ae_all_iff.mpr hce_mul,
        ae_all_iff.mpr fun p : Fin d × Fin d ↦ hΓ_eq p.1 p.2] with ω h1 h2 h3
      rw [h1]
      simp only [Fintype.sum_prod_type, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hm_ij : μ[fun ω ↦ (Xn ω i * Xn ω j) * (θ' ω i * θ' ω j) | m] ω =
          (Xn ω i * Xn ω j) * μ[fun ω ↦ θ' ω i * θ' ω j | m] ω := h2 (i, j)
      rw [hm_ij, h3 (i, j)]; ring
    · have hexp : (fun ω ↦ θ' ω i * ⟪θ' ω, Xn ω⟫_ℝ) =
          fun ω ↦ ∑ j : Fin d, Xn ω j * (θ' ω i * θ' ω j) := by
        ext ω
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hexp]
      filter_upwards [condExp_sum (m := m) (fun j ω ↦ Xn ω j * (θ' ω i * θ' ω j)) (hint1 i),
        ae_all_iff.mpr fun j ↦ hcore i j] with ω h1 h2
      rw [h1]
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [h2 j]; ring
  have h_all_n : ∀ n : ℕ, ∀ᵐ ω ∂μ, ω ∈ B n →
      (μ[fun ω' ↦ ⟪θ' ω', X ω'⟫_ℝ ^ 2 | m] ω =
        (X ω).ofLp ⬝ᵥ (Γ ω *ᵥ (X ω).ofLp)) ∧
      (∀ i : Fin d,
        μ[fun ω' ↦ θ' ω' i * ⟪θ' ω', X ω'⟫_ℝ | m] ω =
          (Γ ω *ᵥ (X ω).ofLp) i) := fun n ↦ by
    let ind : Ω → ℝ := (B n).indicator 1
    let Xn : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ind ω • X ω
    obtain ⟨h2n, h3n⟩ := htrunc n
    have hpull2 := condExp_indicator_mul hm (hB_meas n) hθ'X.integrable_sq
    have hpull3 (i : Fin d) :=
      condExp_indicator_mul hm (hB_meas n) ((memLp_coord_eucl hθ' i).integrable_mul hθ'X)
    have heq2 : (fun ω' ↦ ind ω' * ⟪θ' ω', X ω'⟫_ℝ ^ 2) = fun ω' ↦ ⟪θ' ω', Xn ω'⟫_ℝ ^ 2 := by
      ext ω'; by_cases hω' : ω' ∈ B n <;> simp [Xn, ind, hω']
    have heq3 (i : Fin d) : (fun ω' ↦ ind ω' * (θ' ω' i * ⟪θ' ω', X ω'⟫_ℝ)) =
        fun ω' ↦ θ' ω' i * ⟪θ' ω', Xn ω'⟫_ℝ := by
      ext ω'; simp [Xn, inner_smul_right]; ring
    filter_upwards [hpull2, h2n, ae_all_iff.mpr hpull3, ae_all_iff.mpr h3n] with
      ω hp2 h2 hp3 h3 hω
    have hind1 : ind ω = 1 := by simp [ind, hω]
    refine ⟨?_, fun i ↦ ?_⟩
    · have hp := hp2
      change ind ω * μ[fun ω' ↦ ⟪θ' ω', X ω'⟫_ℝ ^ 2 | m] ω =
        μ[fun ω' ↦ ind ω' * ⟪θ' ω', X ω'⟫_ℝ ^ 2 | m] ω at hp
      rw [hind1, one_mul, heq2, h2] at hp
      simpa only [Set.indicator_of_mem hω, Pi.one_apply, one_smul] using hp
    · have hp := hp3 i
      change ind ω * μ[fun ω' ↦ θ' ω' i * ⟪θ' ω', X ω'⟫_ℝ | m] ω =
        μ[fun ω' ↦ ind ω' * (θ' ω' i * ⟪θ' ω', X ω'⟫_ℝ) | m] ω at hp
      rw [hind1, one_mul, heq3 i, h3 i] at hp
      simpa only [Set.indicator_of_mem hω, Pi.one_apply, one_smul] using hp
  have hpart23 :
      (μ[fun ω ↦ ⟪θ' ω, X ω⟫_ℝ ^ 2 | m] =ᵐ[μ] fun ω ↦ (X ω).ofLp ⬝ᵥ (Γ ω *ᵥ (X ω).ofLp)) ∧
      (∀ i : Fin d, μ[fun ω ↦ θ' ω i * ⟪θ' ω, X ω⟫_ℝ | m] =ᵐ[μ] fun ω ↦ (Γ ω *ᵥ (X ω).ofLp) i) := by
    have hall : ∀ᵐ ω ∂μ,
        (μ[fun ω' ↦ ⟪θ' ω', X ω'⟫_ℝ ^ 2 | m] ω = (X ω).ofLp ⬝ᵥ (Γ ω *ᵥ (X ω).ofLp)) ∧
        (∀ i : Fin d, μ[fun ω' ↦ θ' ω' i * ⟪θ' ω', X ω'⟫_ℝ | m] ω = (Γ ω *ᵥ (X ω).ofLp) i) := by
      filter_upwards [ae_all_iff.mpr h_all_n] with ω hω
      obtain ⟨n, hn⟩ := exists_nat_ge ‖X ω‖
      exact hω n hn
    exact ⟨hall.mono fun _ h ↦ h.1, fun i ↦ hall.mono fun _ h ↦ h.2 i⟩
  refine ⟨fun v ↦ ?_, hpart23.1, hpart23.2⟩
  have hlin_v : (fun ω ↦ (v ⬝ᵥ (θ' ω).ofLp) * ⟪θ' ω, X ω⟫_ℝ) =
      fun ω ↦ ∑ i : Fin d, v i * (θ' ω i * ⟪θ' ω, X ω⟫_ℝ) := by
    ext ω; simp only [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hlin_v]
  filter_upwards [condExp_sum_smul v (fun i ω ↦ θ' ω i * ⟪θ' ω, X ω⟫_ℝ)
    fun i ↦ (memLp_coord_eucl hθ' i).integrable_mul hθ'X, ae_all_iff.mpr hpart23.2] with ω h1 h2
  rw [h1]
  have hsym : (Γ ω)ᵀ = Γ ω :=
    Matrix.isHermitian_iff_isSymm.mp (isHermitian_condCovMatrix μ m θ ω)
  have hdot_symm : (X ω).ofLp ⬝ᵥ (Γ ω *ᵥ v) = v ⬝ᵥ (Γ ω *ᵥ (X ω).ofLp) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym, dotProduct_comm]
  rw [hdot_symm]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h2 i]

private lemma quadForm_rankOne_outer {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℝ}
    (hΓ : Γ.IsHermitian) (x v : Fin d → ℝ) :
    v ⬝ᵥ ((Γ * Matrix.vecMulVec x x * Γ) *ᵥ v) = (x ⬝ᵥ (Γ *ᵥ v)) ^ 2 := by
  have hsym : Γᵀ = Γ := Matrix.isHermitian_iff_isSymm.mp hΓ
  have hmul : (Γ * Matrix.vecMulVec x x * Γ) *ᵥ v = (x ⬝ᵥ (Γ *ᵥ v)) • (Γ *ᵥ x) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, vecMulVec_apply, Pi.smul_apply,
      smul_eq_mul]
    let g : Fin d → Fin d → ℝ := Γ
    change ∑ j, (∑ k, (∑ m, g i m * (x m * x k)) * g k j) * v j =
      (∑ k, x k * ∑ j, g k j * v j) * ∑ m, g i m * x m
    calc ∑ j, (∑ k, (∑ m, g i m * (x m * x k)) * g k j) * v j
        = ∑ j, ∑ k, ((∑ m, g i m * (x m * x k)) * g k j) * v j :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul _ _ _
      _ = ∑ k, ∑ j, ((∑ m, g i m * (x m * x k)) * g k j) * v j := Finset.sum_comm
      _ = ∑ k, (∑ m, g i m * x m) * (x k * ∑ j, g k j * v j) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
      _ = (∑ k, x k * ∑ j, g k j * v j) * ∑ m, g i m * x m := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hxv : v ⬝ᵥ (Γ *ᵥ x) = x ⬝ᵥ (Γ *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym, dotProduct_comm]
  rw [hmul, dotProduct_smul, smul_eq_mul, hxv, sq]

private lemma quad_bound_of_forall_rat {lhs a b c : ℝ} (hc : 0 ≤ c)
    (hq : ∀ q : ℚ, lhs ≤ a - 2 * (q : ℝ) * b + (q : ℝ) ^ 2 * c) :
    lhs ≤ a - c⁻¹ * b ^ 2 := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hb0 : b = 0 := by
      by_contra hb
      rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
      · obtain ⟨q, hq_lt⟩ := exists_rat_lt ((a - lhs) / (2 * b))
        have h1 : a - lhs < 2 * (q : ℝ) * b := by
          calc a - lhs < (q : ℝ) * (2 * b) :=
                (lt_div_iff_of_neg (mul_neg_of_pos_of_neg two_pos hb_neg)).mp hq_lt
            _ = 2 * (q : ℝ) * b := by ring
        have hq0 := hq q
        simp only [mul_zero, add_zero] at hq0
        linarith
      · obtain ⟨q, hq_gt⟩ := exists_rat_gt ((a - lhs) / (2 * b))
        have h1 : a - lhs < 2 * (q : ℝ) * b := by
          calc a - lhs < (q : ℝ) * (2 * b) := (div_lt_iff₀ (mul_pos two_pos hb_pos)).mp hq_gt
            _ = 2 * (q : ℝ) * b := by ring
        have hq0 := hq q
        simp only [mul_zero, add_zero] at hq0
        linarith
    have h0 := hq 0
    simp only [hb0, Rat.cast_zero, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero] at h0 ⊢
    exact h0
  · have hreal : ∀ r : ℝ, lhs ≤ a - 2 * r * b + r ^ 2 * c := fun r ↦ by
      have hcont : Continuous (fun t : ℝ ↦ a - 2 * t * b + t ^ 2 * c) := by fun_prop
      have hclosed : IsClosed {t : ℝ | lhs ≤ a - 2 * t * b + t ^ 2 * c} :=
        isClosed_le continuous_const hcont
      exact (hclosed.closure_subset_iff.mpr (by rintro _ ⟨q, rfl⟩; exact hq q))
        (Rat.denseRange_cast r)
    have hopt := hreal (b / c)
    have halg : a - 2 * (b / c) * b + (b / c) ^ 2 * c = a - c⁻¹ * b ^ 2 := by
      field_simp [hc_pos.ne']
      ring
    linarith

/-- **Posterior variance reduction**: for general prior and conditionally linear observations
`E[Y | F_1, θ] = ⟪θ, X⟫` with conditional noise variance `Var(Y | F_1, θ) = σ²`, the expected
next-step posterior covariance satisfies the Loewner matrix inequality. -/
theorem posteriorVarianceReduction {m₀ m₁ m₂ : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ] (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀)
    {d : ℕ} {θ X : Ω → EuclideanSpace ℝ (Fin d)} {Y σSq : Ω → ℝ}
    (hθ : MemLp θ 2 μ) (hX_meas : Measurable[m₁] X) (hX : MemLp X 2 μ)
    (hθX : MemLp (fun ω ↦ ⟪θ ω, X ω⟫_ℝ) 2 μ)
    (hY_meas : Measurable[m₂] Y) (hY : MemLp Y 2 μ)
    (hσ : Integrable σSq μ) (hσ_nn : 0 ≤ᵐ[μ] σSq)
    (hY_mean : μ[Y | m₁ ⊔ MeasurableSpace.comap θ inferInstance] =ᵐ[μ] fun ω ↦ ⟪θ ω, X ω⟫_ℝ)
    (hY_var : Var[Y; μ | m₁ ⊔ MeasurableSpace.comap θ inferInstance] =ᵐ[μ] σSq) :
    let Γ₁ := ProbabilityTheory.condCovMatrix μ m₁ θ θ
    let Γ₂ := ProbabilityTheory.condCovMatrix μ m₂ θ θ
    ∀ᵐ ω ∂μ, condExpMatrix μ m₁ Γ₂ ω ≤
      Γ₁ ω -
        ((μ[σSq | m₁] ω + (X ω).ofLp ⬝ᵥ (Γ₁ ω *ᵥ (X ω).ofLp))⁻¹) •
          (Γ₁ ω * Matrix.vecMulVec (X ω).ofLp (X ω).ofLp * Γ₁ ω) := by
  intro Γ₁ Γ₂
  have hm₁ : m₁ ≤ m₀ := hm₁₂.trans hm₂
  let mθ : MeasurableSpace Ω := m₁ ⊔ MeasurableSpace.comap θ inferInstance
  have hΓ₁_psd : ∀ᵐ ω ∂μ, (Γ₁ ω).PosSemidef := posSemidef_condCovMatrix_ae (m := m₁) hθ
  have hΓ₂_int (i j : Fin d) : Integrable (fun ω ↦ Γ₂ ω i j) μ := integrable_condExp
  have htot_le : ∀ᵐ ω ∂μ, condExpMatrix μ m₁ Γ₂ ω ≤ Γ₁ ω := by
    have hlaw : ∀ p : Fin d × Fin d,
        (fun ω ↦ condExpMatrix μ m₁ Γ₂ ω p.1 p.2 +
          condCovMatrix μ m₁ (μ[θ | m₂]) (μ[θ | m₂]) ω p.1 p.2) =ᵐ[μ]
            fun ω ↦ Γ₁ ω p.1 p.2 := fun p ↦ by
      have hc := condExp_condCov_add_condCov_condExp (μ := μ) hm₁₂ hm₂
        (memLp_coord_eucl hθ p.1) (memLp_coord_eucl hθ p.2)
      have hce_g2 : μ[cov[fun ω ↦ θ ω p.1, fun ω ↦ θ ω p.2; μ | m₂] | m₁] =ᵐ[μ]
          fun ω ↦ condExpMatrix μ m₁ Γ₂ ω p.1 p.2 := by
        refine condExp_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        rw [condCov_def]
        rfl
      have hcov_m1 : cov[μ[fun ω ↦ θ ω p.1 | m₂], μ[fun ω ↦ θ ω p.2 | m₂]; μ | m₁] =ᵐ[μ]
          fun ω ↦ condCovMatrix μ m₁ (μ[θ | m₂]) (μ[θ | m₂]) ω p.1 p.2 := by
        refine (condCov_congr_ae (m := m₁)
          (condExp_coord_eucl_ae (m := m₂) hθ p.1).symm
          (condExp_coord_eucl_ae (m := m₂) hθ p.2).symm).trans (Eventually.of_forall fun ω ↦ ?_)
        rw [condCov_def]
        rfl
      filter_upwards [hc, hce_g2, hcov_m1] with ω h1 h2 h3
      have h1' : μ[cov[fun ω ↦ θ ω p.1, fun ω ↦ θ ω p.2; μ | m₂] | m₁] ω +
          cov[μ[fun ω ↦ θ ω p.1 | m₂], μ[fun ω ↦ θ ω p.2 | m₂]; μ | m₁] ω =
            cov[fun ω ↦ θ ω p.1, fun ω ↦ θ ω p.2; μ | m₁] ω := h1
      rw [h2, h3, condCov_def] at h1'
      exact h1'
    have hcov_psd := posSemidef_condCovMatrix_ae (m := m₁) (hθ.condExp (m := m₂) one_le_two)
    filter_upwards [ae_all_iff.mpr hlaw, hcov_psd] with ω hω hpsd
    rw [Matrix.le_iff]
    convert hpsd using 1
    ext i j
    have hij := hω (i, j)
    simp only [Matrix.sub_apply] at hij ⊢
    linarith
  by_cases hmθ : mθ ≤ m₀
  · have h₁_le_mθ : m₁ ≤ mθ := le_sup_left
    have hθ_mθ : Measurable[mθ] θ := (comap_measurable θ).mono le_sup_right le_rfl
    let θHat : Ω → EuclideanSpace ℝ (Fin d) := μ[θ | m₁]
    let θ' : Ω → EuclideanSpace ℝ (Fin d) := θ - θHat
    have hθHat : MemLp θHat 2 μ := hθ.condExp one_le_two
    have hθ' : MemLp θ' 2 μ := hθ.sub hθHat
    let g_shift : Ω → ℝ := fun ω ↦ ⟪θHat ω, X ω⟫_ℝ
    have hg_shift_m₁ : Measurable[m₁] g_shift :=
      continuous_inner.measurable.comp (stronglyMeasurable_condExp.measurable.prodMk hX_meas)
    have hg_shift_lp : MemLp g_shift 2 μ :=
      (hθX.condExp (m := m₁) one_le_two).ae_eq (condExp_inner_of_measurable_right hθ hX_meas hX)
    let Y' : Ω → ℝ := Y - g_shift
    have hY'_m₂ : Measurable[m₂] Y' := hY_meas.sub (hg_shift_m₁.mono hm₁₂ le_rfl)
    have hY' : MemLp Y' 2 μ := hY.sub hg_shift_lp
    have hθ'X_lp : MemLp (fun ω ↦ ⟪θ' ω, X ω⟫_ℝ) 2 μ := by
      have hsub : (fun ω ↦ ⟪θ' ω, X ω⟫_ℝ) = (fun ω ↦ ⟪θ ω, X ω⟫_ℝ) - g_shift := by
        ext ω; simp [θ', g_shift, inner_sub_left]
      rw [hsub]; exact hθX.sub hg_shift_lp
    have hg_ce : μ[g_shift | mθ] = g_shift :=
      condExp_of_stronglyMeasurable hmθ (hg_shift_m₁.mono h₁_le_mθ le_rfl).stronglyMeasurable
        (hg_shift_lp.integrable one_le_two)
    have hY'_mean : μ[Y' | mθ] =ᵐ[μ] fun ω ↦ ⟪θ' ω, X ω⟫_ℝ := by
      filter_upwards [condExp_sub (hY.integrable one_le_two)
        (hg_shift_lp.integrable one_le_two) mθ, hY_mean] with ω h1 h2
      simp only [Y', Pi.sub_apply] at h1 ⊢
      rw [h1, hg_ce, h2]
      simp [θ', g_shift, inner_sub_left]
    have hY'_var : Var[Y'; μ | mθ] =ᵐ[μ] σSq := by
      have hres_eq : (Y' - μ[Y' | mθ]) * (Y' - μ[Y' | mθ]) =ᵐ[μ]
          (Y - μ[Y | mθ]) * (Y - μ[Y | mθ]) := by
        filter_upwards [condExp_sub (hY.integrable one_le_two)
          (hg_shift_lp.integrable one_le_two) mθ] with ω hω
        simp only [Pi.mul_apply, Pi.sub_apply, Y'] at hω ⊢
        rw [hω, hg_ce]; ring
      rw [← condCov_self, condCov_def]
      refine (condExp_congr_ae hres_eq).trans ?_
      rw [← condCov_def, condCov_self]
      exact hY_var
    obtain ⟨hpull_v, hpull_sq, _⟩ := condExp_pullOut_inner_residual hm₁ hθ hX_meas hX hθX
    have hY'_sq_m₁ :
        μ[Y' ^ 2 | m₁] =ᵐ[μ]
          fun ω ↦ μ[σSq | m₁] ω + (X ω).ofLp ⬝ᵥ (Γ₁ ω *ᵥ (X ω).ofLp) := by
      have hpyth := condExp_sub_sq_ae_eq (μ := μ) hmθ hY' (memLp_const 0)
        (stronglyMeasurable_const (b := (0 : ℝ))).aestronglyMeasurable
      have hsub0 : (Y' - fun _ : Ω ↦ (0 : ℝ)) ^ 2 = Y' ^ 2 := by ext ω; simp
      rw [hsub0] at hpyth
      have hsq_mθ : μ[Y' ^ 2 | mθ] =ᵐ[μ] σSq + fun ω ↦ ⟪θ' ω, X ω⟫_ℝ ^ 2 := by
        filter_upwards [hpyth, hY'_var, hY'_mean] with ω h1 h2 h3
        simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply, sub_zero] at h1 ⊢
        rw [h1, h2, h3]
      have htower := condExp_condExp_of_le (μ := μ) (f := Y' ^ 2) h₁_le_mθ hmθ
      have hadd := condExp_add (m := m₁) hσ hθ'X_lp.integrable_sq
      filter_upwards [htower, condExp_congr_ae (m := m₁) hsq_mθ, hadd, hpull_sq] with ω h1 h2 h3 h4
      rw [← h1, h2, h3]
      simp only [Pi.add_apply]
      rw [h4]
    have hvar_v_bound (v : Fin d → ℝ) :
        ∀ᵐ ω ∂μ,
          v ⬝ᵥ (condExpMatrix μ m₁ Γ₂ ω *ᵥ v) ≤
            v ⬝ᵥ (Γ₁ ω *ᵥ v) -
              ((μ[σSq | m₁] ω + (X ω).ofLp ⬝ᵥ (Γ₁ ω *ᵥ (X ω).ofLp))⁻¹) *
                ((X ω).ofLp ⬝ᵥ (Γ₁ ω *ᵥ v)) ^ 2 := by
      let Zv : Ω → ℝ := fun ω ↦ v ⬝ᵥ (θ ω).ofLp
      let Z'v : Ω → ℝ := fun ω ↦ v ⬝ᵥ (θ' ω).ofLp
      have hZv : MemLp Zv 2 μ := memLp_dotProduct_const hθ v
      have hZ'v : MemLp Z'v 2 μ := memLp_dotProduct_const hθ' v
      have hshift_v : MemLp (fun ω ↦ v ⬝ᵥ (θHat ω).ofLp) 2 μ := memLp_dotProduct_const hθHat v
      have hshift_v_sm : StronglyMeasurable[m₁] (fun ω ↦ v ⬝ᵥ (θHat ω).ofLp) := by
        have hsum : (fun ω ↦ v ⬝ᵥ (θHat ω).ofLp) = fun ω ↦ ∑ i, v i * θHat ω i := by
          ext ω; simp [dotProduct]
        rw [hsum]
        exact (Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp
            stronglyMeasurable_condExp.measurable)).stronglyMeasurable
      have hvar_shift (m' : MeasurableSpace Ω) (hm₁_m' : m₁ ≤ m') (hm'_m₀ : m' ≤ m₀) :
          Var[Z'v; μ | m'] =ᵐ[μ] Var[Zv; μ | m'] := by
        have hce_s : μ[fun ω ↦ v ⬝ᵥ (θHat ω).ofLp | m'] = fun ω ↦ v ⬝ᵥ (θHat ω).ofLp :=
          condExp_of_stronglyMeasurable hm'_m₀ (hshift_v_sm.mono hm₁_m')
            (hshift_v.integrable one_le_two)
        have hsub_z : Z'v = Zv - fun ω ↦ v ⬝ᵥ (θHat ω).ofLp := by
          ext ω; simp [Z'v, Zv, θ', dotProduct_sub]
        have hres : (Z'v - μ[Z'v | m']) * (Z'v - μ[Z'v | m']) =ᵐ[μ]
            (Zv - μ[Zv | m']) * (Zv - μ[Zv | m']) := by
          rw [hsub_z]
          filter_upwards [condExp_sub (hZv.integrable one_le_two)
            (hshift_v.integrable one_le_two) m'] with ω hω
          simp only [Pi.mul_apply, Pi.sub_apply] at hω ⊢
          rw [hω, hce_s]; ring
        rw [← condCov_self, condCov_def, ← condCov_self, condCov_def]
        exact condExp_congr_ae hres
      have hZ'v_sq_m₁ : μ[Z'v ^ 2 | m₁] =ᵐ[μ] fun ω ↦ v ⬝ᵥ (Γ₁ ω *ᵥ v) := by
        have hce0 : μ[Z'v | m₁] =ᵐ[μ] 0 := by
          have hsub_z : Z'v = Zv - fun ω ↦ v ⬝ᵥ (θHat ω).ofLp := by
            ext ω; simp [Z'v, Zv, θ', dotProduct_sub]
          have hce_s : μ[fun ω ↦ v ⬝ᵥ (θHat ω).ofLp | m₁] = fun ω ↦ v ⬝ᵥ (θHat ω).ofLp :=
            condExp_of_stronglyMeasurable hm₁ hshift_v_sm (hshift_v.integrable one_le_two)
          have hlin : μ[Zv | m₁] =ᵐ[μ] fun ω ↦ v ⬝ᵥ (θHat ω).ofLp := by
            have hsum : Zv = fun ω ↦ ∑ i : Fin d, v i * θ ω i := rfl
            rw [hsum]
            filter_upwards [condExp_sum_smul v (fun i ω ↦ θ ω i)
              fun i ↦ (memLp_coord_eucl hθ i).integrable one_le_two,
              ae_all_iff.mpr fun i ↦ condExp_coord_eucl_ae (m := m₁) hθ i] with ω h1 h2
            rw [h1]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [← h2 i]
          rw [hsub_z]
          filter_upwards [condExp_sub (hZv.integrable one_le_two)
            (hshift_v.integrable one_le_two) m₁, hlin] with ω h1 h2
          simp only [Pi.sub_apply, Pi.zero_apply] at h1 ⊢
          rw [h1, hce_s, h2, sub_self]
        have hvar1 : Var[Z'v; μ | m₁] =ᵐ[μ] μ[Z'v ^ 2 | m₁] := by
          rw [← condCov_self, condCov_def]
          refine condExp_congr_ae ?_
          filter_upwards [hce0] with ω hω
          simp [hω, sq]
        filter_upwards [hvar1, hvar_shift m₁ le_rfl hm₁, condVar_dotProduct_ae_eq (m := m₁) hθ v]
          with ω h1 h2 h3
        rw [← h1, h2, h3]
      have hZ'v_Y'_m₁ : μ[Z'v * Y' | m₁] =ᵐ[μ] fun ω ↦ (X ω).ofLp ⬝ᵥ (Γ₁ ω *ᵥ v) := by
        have htower := condExp_condExp_of_le (μ := μ) (f := Z'v * Y') h₁_le_mθ hmθ
        have hZ'v_mθ : StronglyMeasurable[mθ] Z'v := by
          have hsum : Z'v = fun ω ↦ ∑ i, v i * (θ ω i - θHat ω i) := by
            ext ω; simp [Z'v, θ', dotProduct]
          rw [hsum]
          exact (Finset.measurable_sum Finset.univ fun i _ ↦
            measurable_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp hθ_mθ).sub
              ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp
                (stronglyMeasurable_condExp.measurable.mono h₁_le_mθ le_rfl)))).stronglyMeasurable
        have hpull := condExp_mul_of_stronglyMeasurable_left (m := mθ) hZ'v_mθ
          (hZ'v.integrable_mul hY') (hY'.integrable one_le_two)
        have hinner_eq : (Z'v * μ[Y' | mθ]) =ᵐ[μ]
            fun ω ↦ (v ⬝ᵥ (θ' ω).ofLp) * ⟪θ' ω, X ω⟫_ℝ := by
          filter_upwards [hY'_mean] with ω hω
          simp only [Pi.mul_apply, Z'v, hω]
        filter_upwards [htower, condExp_congr_ae (m := m₁) hpull,
          condExp_congr_ae (m := m₁) hinner_eq, hpull_v v] with ω h1 h2 h3 h4
        rw [← h1, h2, h3, h4]
      have hrat_q (q : ℚ) : ∀ᵐ ω ∂μ,
          v ⬝ᵥ (condExpMatrix μ m₁ Γ₂ ω *ᵥ v) ≤
            v ⬝ᵥ (Γ₁ ω *ᵥ v) - 2 * (q : ℝ) * ((X ω).ofLp ⬝ᵥ (Γ₁ ω *ᵥ v)) +
              (q : ℝ) ^ 2 * (μ[σSq | m₁] ω + (X ω).ofLp ⬝ᵥ (Γ₁ ω *ᵥ (X ω).ofLp)) := by
        have hqY'_sm : StronglyMeasurable[m₂] ((q : ℝ) • Y') :=
          (hY'_m₂.const_smul (q : ℝ)).stronglyMeasurable
        have hqY'_lp : MemLp ((q : ℝ) • Y') 2 μ := hY'.const_smul (q : ℝ)
        have hpyth2 := condExp_sub_sq_ae_eq (μ := μ) hm₂ hZ'v hqY'_lp hqY'_sm.aestronglyMeasurable
        have hle_m₂ : Var[Z'v; μ | m₂] ≤ᵐ[μ] μ[(Z'v - (q : ℝ) • Y') ^ 2 | m₂] := by
          filter_upwards [hpyth2] with ω hω
          rw [hω, Pi.add_apply, Pi.pow_apply]
          exact le_add_of_nonneg_right (sq_nonneg _)
        have hmono := condExp_mono (m := m₁) (μ := μ) integrable_condExp integrable_condExp hle_m₂
        have htower2 := condExp_condExp_of_le (μ := μ) (f := (Z'v - (q : ℝ) • Y') ^ 2) hm₁₂ hm₂
        have hexp : (Z'v - (q : ℝ) • Y') ^ 2 =
            (Z'v ^ 2 - (2 * (q : ℝ)) • (Z'v * Y')) + ((q : ℝ) ^ 2) • (Y' ^ 2) := by
          ext ω
          simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply,
            smul_eq_mul]
          ring
        have h1_int : Integrable (Z'v ^ 2) μ := hZ'v.integrable_sq
        have h2_int : Integrable ((2 * (q : ℝ)) • (Z'v * Y')) μ :=
          (hZ'v.integrable_mul hY').smul (2 * (q : ℝ))
        have h3_int : Integrable (((q : ℝ) ^ 2) • (Y' ^ 2)) μ :=
          hY'.integrable_sq.smul ((q : ℝ) ^ 2)
        have hce_add := condExp_add (m := m₁) (h1_int.sub h2_int) h3_int
        have hce_sub := condExp_sub (m := m₁) h1_int h2_int
        have hce_smul2 := condExp_smul (μ := μ) (2 * (q : ℝ)) (Z'v * Y') m₁
        have hce_smul3 := condExp_smul (μ := μ) ((q : ℝ) ^ 2) (Y' ^ 2) m₁
        have hvar_m₂ := condExp_congr_ae (m := m₁) (hvar_shift m₂ hm₁₂ hm₂)
        have hvd_m₂ := condExp_congr_ae (m := m₁) (condVar_dotProduct_ae_eq (m := m₂) hθ v)
        have hceM := condExp_dotProduct_condExpMatrix_ae (m := m₁) hΓ₂_int v
        filter_upwards [hmono, htower2, hce_add, hce_sub, hce_smul2, hce_smul3,
          hvar_m₂, hvd_m₂, hceM, hZ'v_sq_m₁, hZ'v_Y'_m₁, hY'_sq_m₁] with
            ω hm ht ha hs hs2 hs3 hvs hvd hceM hz2 hzy hy2
        have hlin_eq : μ[(Z'v - (q : ℝ) • Y') ^ 2 | m₁] ω =
            μ[Z'v ^ 2 | m₁] ω - 2 * (q : ℝ) * μ[Z'v * Y' | m₁] ω +
              (q : ℝ) ^ 2 * μ[Y' ^ 2 | m₁] ω := by
          rw [hexp, ha]
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hs hs2 hs3 ⊢
          rw [hs, hs2, hs3]
        have hlhs_eq : μ[Var[Z'v; μ | m₂] | m₁] ω = v ⬝ᵥ (condExpMatrix μ m₁ Γ₂ ω *ᵥ v) := by
          rw [hvs, hvd, hceM]
        change μ[Var[Z'v; μ | m₂] | m₁] ω ≤ μ[μ[(Z'v - (q : ℝ) • Y') ^ 2 | m₂] | m₁] ω at hm
        rw [hlhs_eq, ht, hlin_eq, hz2, hzy, hy2] at hm
        exact hm
      filter_upwards [ae_all_iff.mpr hrat_q, condExp_nonneg (m := m₁) hσ_nn, hΓ₁_psd] with
        ω hq hσ_m₁ hΓ₁
      have hc : 0 ≤ μ[σSq | m₁] ω + (X ω).ofLp ⬝ᵥ (Γ₁ ω *ᵥ (X ω).ofLp) :=
        add_nonneg hσ_m₁ (by simpa only [star_trivial] using hΓ₁.dotProduct_mulVec_nonneg _)
      exact quad_bound_of_forall_rat hc hq
    filter_upwards [ae_all_iff.mpr fun q : Fin d → ℚ ↦ hvar_v_bound (fun i ↦ (q i : ℝ)),
      isHermitian_condExpMatrix_ae (m := m₁)
        (Eventually.of_forall fun ω ↦ isHermitian_condCovMatrix μ m₂ θ ω),
      hΓ₁_psd] with ω hrat hΓ₂_herm hΓ₁
    let c : ℝ := (μ[σSq | m₁] ω + (X ω).ofLp ⬝ᵥ (Γ₁ ω *ᵥ (X ω).ofLp))⁻¹
    let R : Matrix (Fin d) (Fin d) ℝ :=
      Γ₁ ω - c • (Γ₁ ω * Matrix.vecMulVec (X ω).ofLp (X ω).ofLp * Γ₁ ω)
    have hR_herm : R.IsHermitian := by
      have houter : (Γ₁ ω * Matrix.vecMulVec (X ω).ofLp (X ω).ofLp * Γ₁ ω).IsHermitian := by
        have h1 : (Matrix.vecMulVec (X ω).ofLp (X ω).ofLp).IsHermitian :=
          (posSemidef_vecMulVec_self_star (X ω).ofLp).isHermitian
        simpa only [hΓ₁.isHermitian.eq] using isHermitian_mul_mul_conjTranspose (Γ₁ ω) h1
      exact hΓ₁.isHermitian.sub (houter.smul (IsSelfAdjoint.all c))
    rw [Matrix.le_iff]
    refine posSemidef_of_rat_nonneg (hR_herm.sub hΓ₂_herm) fun q ↦ ?_
    set v : Fin d → ℝ := fun i ↦ (q i : ℝ)
    have hq_v := hrat q
    have hquad_outer := quadForm_rankOne_outer hΓ₁.isHermitian (X ω).ofLp v
    have hlin : v ⬝ᵥ ((R - condExpMatrix μ m₁ Γ₂ ω) *ᵥ v) =
        v ⬝ᵥ (Γ₁ ω *ᵥ v) - c * ((X ω).ofLp ⬝ᵥ (Γ₁ ω *ᵥ v)) ^ 2 -
          v ⬝ᵥ (condExpMatrix μ m₁ Γ₂ ω *ᵥ v) := by
      simp only [R, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        hquad_outer]
    rw [hlin]
    linarith
  · have hce0 : μ[Y | mθ] = 0 := condExp_of_not_le hmθ
    have hθX0 : (fun ω ↦ ⟪θ ω, X ω⟫_ℝ) =ᵐ[μ] 0 := by
      filter_upwards [hY_mean] with ω hω
      rw [← hω, hce0]
    have hmean0 : (fun ω ↦ ⟪μ[θ | m₁] ω, X ω⟫_ℝ) =ᵐ[μ] 0 := by
      have hce_in := condExp_inner_of_measurable_right (m := m₁) hθ hX_meas hX
      filter_upwards [hce_in, condExp_congr_ae (m := m₁) hθX0] with ω h1 h2
      rw [← h1, h2, condExp_zero]
    let θ' : Ω → EuclideanSpace ℝ (Fin d) := θ - μ[θ | m₁]
    have hθ'X0 : (fun ω ↦ ⟪θ' ω, X ω⟫_ℝ) =ᵐ[μ] 0 := by
      filter_upwards [hθX0, hmean0] with ω h1 h2
      simp only [θ', Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢
      rw [inner_sub_left, h1, h2, sub_zero]
    obtain ⟨_, _, hpull_i⟩ := condExp_pullOut_inner_residual hm₁ hθ hX_meas hX hθX
    have hΓX0 : ∀ᵐ ω ∂μ, Γ₁ ω *ᵥ (X ω).ofLp = 0 := by
      have hi (i : Fin d) : ∀ᵐ ω ∂μ, (Γ₁ ω *ᵥ (X ω).ofLp) i = 0 := by
        have hzero : μ[fun ω ↦ θ' ω i * ⟪θ' ω, X ω⟫_ℝ | m₁] =ᵐ[μ] 0 := by
          refine (condExp_congr_ae ?_).trans (EventuallyEq.of_eq condExp_zero)
          filter_upwards [hθ'X0] with ω hω
          simp [hω]
        filter_upwards [hpull_i i, hzero] with ω h1 h2
        rw [← h1, h2]; rfl
      filter_upwards [ae_all_iff.mpr hi] with ω hω
      exact funext hω
    filter_upwards [htot_le, hΓX0] with ω hle h0
    simpa only [mul_vecMulVec_mul_eq_zero h0, smul_zero, sub_zero] using hle

/-- **Posterior variance reduction with conditional variance upper bound**: replacing
`μ[σSq | m₁]` by any almost-sure upper bound `σBarSq` preserves the Loewner inequality. -/
theorem posteriorVarianceReduction_of_upperBound {m₀ m₁ m₂ : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ] (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀)
    {d : ℕ} {θ X : Ω → EuclideanSpace ℝ (Fin d)} {Y σSq σBarSq : Ω → ℝ}
    (hθ : MemLp θ 2 μ) (hX_meas : Measurable[m₁] X) (hX : MemLp X 2 μ)
    (hθX : MemLp (fun ω ↦ ⟪θ ω, X ω⟫_ℝ) 2 μ)
    (hY_meas : Measurable[m₂] Y) (hY : MemLp Y 2 μ)
    (hσ : Integrable σSq μ) (hσ_nn : 0 ≤ᵐ[μ] σSq)
    (hY_mean : μ[Y | m₁ ⊔ MeasurableSpace.comap θ inferInstance] =ᵐ[μ] fun ω ↦ ⟪θ ω, X ω⟫_ℝ)
    (hY_var : Var[Y; μ | m₁ ⊔ MeasurableSpace.comap θ inferInstance] =ᵐ[μ] σSq)
    (hσBar : μ[σSq | m₁] ≤ᵐ[μ] σBarSq) :
    let Γ₁ := ProbabilityTheory.condCovMatrix μ m₁ θ θ
    let Γ₂ := ProbabilityTheory.condCovMatrix μ m₂ θ θ
    ∀ᵐ ω ∂μ, condExpMatrix μ m₁ Γ₂ ω ≤
      Γ₁ ω -
        ((σBarSq ω + (X ω).ofLp ⬝ᵥ (Γ₁ ω *ᵥ (X ω).ofLp))⁻¹) •
          (Γ₁ ω * Matrix.vecMulVec (X ω).ofLp (X ω).ofLp * Γ₁ ω) := by
  intro Γ₁ Γ₂
  have hm₁ : m₁ ≤ m₀ := hm₁₂.trans hm₂
  have hbase := posteriorVarianceReduction hm₁₂ hm₂ hθ hX_meas hX hθX hY_meas hY hσ hσ_nn
    hY_mean hY_var
  have hΓ₁_psd : ∀ᵐ ω ∂μ, (Γ₁ ω).PosSemidef := posSemidef_condCovMatrix_ae (m := m₁) hθ
  filter_upwards [hbase, hσBar, condExp_nonneg (m := m₁) hσ_nn, hΓ₁_psd] with
    ω hω hle hσ_nn_ω hΓ₁
  let x : Fin d → ℝ := (X ω).ofLp
  let qf : ℝ := x ⬝ᵥ (Γ₁ ω *ᵥ x)
  let a : ℝ := μ[σSq | m₁] ω + qf
  let b : ℝ := σBarSq ω + qf
  let P : Matrix (Fin d) (Fin d) ℝ := Γ₁ ω * Matrix.vecMulVec x x * Γ₁ ω
  have hqf_nn : 0 ≤ qf := by
    simpa only [qf, star_trivial] using hΓ₁.dotProduct_mulVec_nonneg x
  have hσ_nn' : 0 ≤ μ[σSq | m₁] ω := hσ_nn_ω
  have ha_nn : 0 ≤ a := add_nonneg hσ_nn' hqf_nn
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hP_psd : P.PosSemidef := by
    simpa only [P, star_trivial, hΓ₁.isHermitian.eq] using
      (posSemidef_vecMulVec_self_star x).mul_mul_conjTranspose_same (Γ₁ ω)
  have hstep : Γ₁ ω - a⁻¹ • P ≤ Γ₁ ω - b⁻¹ • P := by
    rcases ha_nn.eq_or_lt with ha0 | ha_pos
    · dsimp only [a] at ha0
      have hqf0 : qf = 0 := by linarith
      let S : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt (Γ₁ ω)
      have hS_psd : S.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (Γ₁ ω))
      have hS_symm : Sᵀ = S := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hS_psd.isHermitian.eq]
      have hS_sq : S * S = Γ₁ ω := CFC.sqrt_mul_sqrt_self (Γ₁ ω) hΓ₁.nonneg
      have hSx_dot : (S *ᵥ x) ⬝ᵥ (S *ᵥ x) = 0 := by
        calc (S *ᵥ x) ⬝ᵥ (S *ᵥ x)
            = (Sᵀ *ᵥ x) ⬝ᵥ (S *ᵥ x) := by rw [hS_symm]
          _ = (x ᵥ* S) ⬝ᵥ (S *ᵥ x) := by rw [mulVec_transpose]
          _ = x ⬝ᵥ (S *ᵥ (S *ᵥ x)) := (dotProduct_mulVec x S (S *ᵥ x)).symm
          _ = x ⬝ᵥ ((S * S) *ᵥ x) := by rw [mulVec_mulVec]
          _ = qf := by rw [hS_sq]
          _ = 0 := hqf0
      have hSx0 : S *ᵥ x = 0 := by
        ext i
        have hsum : ∑ j : Fin d, (S *ᵥ x) j ^ 2 = 0 := by
          simpa only [dotProduct, sq] using hSx_dot
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
          fun _ _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i))
      have hΓx0 : Γ₁ ω *ᵥ x = 0 := by
        rw [← hS_sq, ← mulVec_mulVec, hSx0, mulVec_zero]
      have hP0 : P = 0 := mul_vecMulVec_mul_eq_zero hΓx0
      simp [hP0]
    · have hinv_le : b⁻¹ ≤ a⁻¹ := inv_anti₀ ha_pos hab
      rw [Matrix.le_iff]
      have hdiff : (Γ₁ ω - b⁻¹ • P) - (Γ₁ ω - a⁻¹ • P) = (a⁻¹ - b⁻¹) • P := by
        rw [sub_sub_sub_cancel_left, sub_smul]
      rw [hdiff]
      exact hP_psd.smul (sub_nonneg.mpr hinv_le)
  exact hω.trans hstep

/-- **Sherman–Morrison precision form of posterior variance reduction**: when `Γ₁`,
`E[Γ₂ | F_1]`, and `σBarSq` are almost surely positive definite / positive, the expected
posterior covariance inequality inverts into a precision lower bound. -/
theorem posteriorVarianceReduction_inv {m₀ m₁ m₂ : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ] (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀)
    {d : ℕ} {θ X : Ω → EuclideanSpace ℝ (Fin d)} {Y σSq σBarSq : Ω → ℝ}
    (hθ : MemLp θ 2 μ) (hX_meas : Measurable[m₁] X) (hX : MemLp X 2 μ)
    (hθX : MemLp (fun ω ↦ ⟪θ ω, X ω⟫_ℝ) 2 μ)
    (hY_meas : Measurable[m₂] Y) (hY : MemLp Y 2 μ)
    (hσ : Integrable σSq μ) (hσ_nn : 0 ≤ᵐ[μ] σSq)
    (hY_mean : μ[Y | m₁ ⊔ MeasurableSpace.comap θ inferInstance] =ᵐ[μ] fun ω ↦ ⟪θ ω, X ω⟫_ℝ)
    (hY_var : Var[Y; μ | m₁ ⊔ MeasurableSpace.comap θ inferInstance] =ᵐ[μ] σSq)
    (hσBar : μ[σSq | m₁] ≤ᵐ[μ] σBarSq)
    (hσBar_pos : ∀ᵐ ω ∂μ, 0 < σBarSq ω)
    (hΓ₁_pd : ∀ᵐ ω ∂μ, (ProbabilityTheory.condCovMatrix μ m₁ θ θ ω).PosDef)
    (hΓ₂_ce_pd : ∀ᵐ ω ∂μ,
      (condExpMatrix μ m₁ (ProbabilityTheory.condCovMatrix μ m₂ θ θ) ω).PosDef) :
    let Γ₁ := ProbabilityTheory.condCovMatrix μ m₁ θ θ
    let Γ₂ := ProbabilityTheory.condCovMatrix μ m₂ θ θ
    ∀ᵐ ω ∂μ,
      (Γ₁ ω)⁻¹ + (σBarSq ω)⁻¹ • Matrix.vecMulVec (X ω).ofLp (X ω).ofLp ≤
        (condExpMatrix μ m₁ Γ₂ ω)⁻¹ := by
  intro Γ₁ Γ₂
  have hub := posteriorVarianceReduction_of_upperBound hm₁₂ hm₂ hθ hX_meas hX hθX hY_meas hY
    hσ hσ_nn hY_mean hY_var hσBar
  filter_upwards [hub, hσBar_pos, hΓ₁_pd, hΓ₂_ce_pd] with ω hω hs_pos hΓ₁ hΓ₂
  let x : Fin d → ℝ := (X ω).ofLp
  let s : ℝ := σBarSq ω
  let u : Fin d → ℝ := (Real.sqrt s)⁻¹ • x
  have hsqrt_sq : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs_pos.le
  have hu_outer : Matrix.vecMulVec u (star u) = s⁻¹ • Matrix.vecMulVec x x := by
    ext i j
    simp only [u, star_trivial, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
    have hinv_sq : (Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹ = s⁻¹ := by
      rw [← mul_inv, ← sq, hsqrt_sq]
    calc ((Real.sqrt s)⁻¹ * x i) * ((Real.sqrt s)⁻¹ * x j)
        = ((Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹) * (x i * x j) := by ring
      _ = s⁻¹ * (x i * x j) := by rw [hinv_sq]
  let _ : Invertible (Γ₁ ω) := hΓ₁.isUnit.invertible
  have hΓ₁_inv_inv : (Γ₁ ω)⁻¹⁻¹ = Γ₁ ω := inv_inv_of_invertible (Γ₁ ω)
  let M : Matrix (Fin d) (Fin d) ℝ := (Γ₁ ω)⁻¹ + s⁻¹ • Matrix.vecMulVec x x
  have hM_pd : M.PosDef := by
    simpa only [M, hu_outer] using hΓ₁.inv.add_vecMulVec_self_star u
  let _ : Invertible M := hM_pd.isUnit.invertible
  have hM_inv : M⁻¹ =
      Γ₁ ω - (s + x ⬝ᵥ (Γ₁ ω *ᵥ x))⁻¹ • (Γ₁ ω * Matrix.vecMulVec x x * Γ₁ ω) := by
    have hsm := hΓ₁.inv.inv_add_vecMulVec_self_star u
    rw [hu_outer, hΓ₁_inv_inv] at hsm
    change M⁻¹ = _ at hsm
    rw [hsm]
    congr 1
    have hsym : (Γ₁ ω)ᵀ = Γ₁ ω := Matrix.isHermitian_iff_isSymm.mp hΓ₁.isHermitian
    have hquad_u : 1 + star u ⬝ᵥ (Γ₁ ω *ᵥ u) = s⁻¹ * (s + x ⬝ᵥ (Γ₁ ω *ᵥ x)) := by
      have h1 : star u ⬝ᵥ (Γ₁ ω *ᵥ u) = s⁻¹ * (x ⬝ᵥ (Γ₁ ω *ᵥ x)) := by
        simp only [u, star_trivial, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        rw [← mul_assoc, ← mul_inv, ← sq, hsqrt_sq]
      rw [h1, ← mul_inv_cancel₀ hs_pos.ne', mul_comm s s⁻¹]
      ring
    have hvec_u : Matrix.vecMulVec (Γ₁ ω *ᵥ u) (star u ᵥ* Γ₁ ω) =
        s⁻¹ • (Γ₁ ω * Matrix.vecMulVec x x * Γ₁ ω) := by
      ext i j
      simp only [u, star_trivial, mulVec_smul, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.smul_apply, Matrix.mul_apply, Finset.sum_mul]
      have hinv_sq : (Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹ = s⁻¹ := by
        rw [← mul_inv, ← sq, hsqrt_sq]
      have hcol : (((Real.sqrt s)⁻¹ • x) ᵥ* Γ₁ ω) j = (Real.sqrt s)⁻¹ * (Γ₁ ω *ᵥ x) j := by
        rw [← mulVec_transpose, hsym, mulVec_smul, Pi.smul_apply, smul_eq_mul]
      rw [hcol]
      simp only [Matrix.mulVec, dotProduct]
      rw [mul_mul_mul_comm, hinv_sq]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hjl : Γ₁ ω j l = Γ₁ ω l j := congrFun (congrFun hsym l) j
      rw [hjl]; ring
    rw [hquad_u, hvec_u, smul_smul, mul_inv, inv_inv]
    have hcancel : (s * (s + x ⬝ᵥ (Γ₁ ω *ᵥ x))⁻¹) * s⁻¹ = (s + x ⬝ᵥ (Γ₁ ω *ᵥ x))⁻¹ := by
      rw [mul_comm s _, mul_assoc, mul_inv_cancel₀ hs_pos.ne', mul_one]
    rw [hcancel]
  have hle_M : condExpMatrix μ m₁ Γ₂ ω ≤ M⁻¹ := by simpa only [hM_inv] using hω
  have hinv_le := posSemidef_inv_sub_inv_of_posDef hΓ₂ hle_M
  rwa [inv_inv_of_invertible M] at hinv_le

end CondExpMatrix

end Papers.arxiv_2403_11175
