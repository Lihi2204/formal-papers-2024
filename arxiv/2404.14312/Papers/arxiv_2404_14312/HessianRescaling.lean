module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, M. Paul Laiu, Martin
   Frank, Cory D. Hauck, "Structure-preserving neural networks for the regularized entropy-based
   closure of the Boltzmann moment system", arXiv:2404.14312 (v1),
   https://arxiv.org/abs/2404.14312v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14312.DualOptimization
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.Normed.Ring.StableSequence
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Instances.Matrix

/-!
# Hessian Conditioning, Entropy Rescaling, Perspective Extensions, and Gradient Formula

This module establishes the Hessian conditioning analysis, multiplier and entropy rescaling
identities, general perspective extension theorems, and the exact gradient, Hessian, and strict
convexity of the partially regularized entropy under standard Lean axioms:

- Symmetry, positive semidefiniteness at `γ = 0`, positive definiteness for `γ > 0`, eigenvalue
  shift by `+ γ`, exact `L²` condition number identity, and upper bound `1 + γ⁻¹ λ_max` for the
  reduced Hessian `reducedHessian`.
- Multiplier rescaling `α_u^γ = α_{u / u₀}^γ + [(log u₀) / m₀, 0ᵀ]ᵀ`, Fenchel conjugate
  representation of `reducedEntropy`, strict convexity of `reducedEntropy`, Fréchet
  differentiability and continuity of `reducedDualMin`, gradient `∇ ĥ^γ(w) = β_w^γ`, `C²`
  smoothness of `reducedEntropy`, and full entropy rescaling `h^γ(u) = u₀ ĥ^γ(u_# / u₀) +
  (u₀ / m₀) log u₀`.
- General perspective extension `perspectiveEntropy` and `perspectiveHessian`, establishing strict
  convexity, exact gradient, positive definiteness of the extended Hessian, and second derivative
  on the positive half-space `{u : u₀ > 0}`.
- Exact gradient `entropyGrad` and SPD Hessian `entropyHessian` of `partRegEntropy`, together with
  strict convexity of `partRegEntropy` on `{u : u₀ > 0}`.

## Source correspondence

Corresponds to Section 3.2 (Theorem `thm_grad_h`, Lemma `lem_hessian_cond`, Theorem
`thm_reg_rescale`, and Corollary `corr_h_convexity`) and Appendix B.1, B.5, and B.6 of
`arXiv:2404.14312v1`.
-/

@[expose] public section

namespace Papers.arxiv_2404_14312

open MeasureTheory Set Filter
open scoped Matrix RealInnerProductSpace Topology

section Helpers

private theorem continuous_toEuclideanCLM_comp {X : Type*} [TopologicalSpace X] {n : ℕ}
    {A : X → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) :
    Continuous (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)) := by
  classical
  have hfun : (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)) =
      fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
        A x i j • Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.single i j (1 : ℝ)) := by
    funext x
    have hM : A x = ∑ i : Fin n, ∑ j : Fin n, A x i j • Matrix.single i j (1 : ℝ) := by
      ext i j; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    conv_lhs => rw [hM]
    simp_rw [map_sum, map_smul]
  rw [hfun]
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    ((continuous_apply j).comp ((continuous_apply i).comp hA)).smul continuous_const

private theorem isMinOn_of_convexOn_hasGradientAt_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x : E}
    (hconv : ConvexOn ℝ Set.univ f) (hgrad : HasGradientAt f 0 x) :
    IsMinOn f Set.univ x := by
  intro y _
  let g : ℝ → ℝ := fun t ↦ f (x + t • (y - x))
  have hg_deriv : HasDerivAt g 0 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ E 0) (x + (0 : ℝ) • (y - x)) := by
      simpa using hgrad.hasFDerivAt
    have hcomp := hfd.comp_hasDerivAt (0 : ℝ) hline
    exact hcomp.congr_deriv (by simp)
  have hslope : Tendsto (fun t : ℝ ↦ (g t - g 0) / t) (𝓝[>] 0) (𝓝 0) := by
    have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_mono 0 fun t (ht : 0 < t) ↦ ne_of_gt ht
    have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hg_deriv).mono_left hmono
    simpa [slope_def_field, smul_eq_mul, g, div_eq_inv_mul] using h0
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, (g t - g 0) / t ≤ g 1 - g 0 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have h1t : 0 ≤ 1 - t := by linarith [ht.2]
    have hc := hconv.2 (mem_univ x) (mem_univ y) h1t ht.1.le (by ring)
    simp only [smul_eq_mul] at hc
    have hgt : g t ≤ (1 - t) * f x + t * f y := by simpa [g, hcomb] using hc
    have hg0 : g 0 = f x := by simp [g]
    have hg1 : g 1 = f y := by simp [g]
    rw [div_le_iff₀ ht.1, hg0, hg1]
    linarith
  have h0_le : 0 ≤ g 1 - g 0 := le_of_tendsto hslope hle
  have hg0 : g 0 = f x := by simp [g]
  have hg1 : g 1 = f y := by simp [g]
  change f x ≤ f y
  linarith

private theorem hasFDerivAt_frunc_normalizeVec {n : ℕ}
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : u 0 ≠ 0) :
    HasFDerivAt (fun x ↦ frunc (normalizeVec x))
      ((u 0)⁻¹ • (fruncCLM (n := n) -
        (headCoordCLM (n := n)).smulRight (frunc (normalizeVec u)))) u := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ frunc (normalizeVec x)) =
      fun x ↦ (x 0)⁻¹ • frunc x := by
    ext x i; rfl
  rw [hfun]
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x 0)
      (headCoordCLM (n := n)) u :=
    (headCoordCLM (n := n)).hasFDerivAt
  have hinv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ (x 0)⁻¹)
      ((-(u 0 ^ 2)⁻¹) • headCoordCLM (n := n)) u :=
    (hasDerivAt_inv hu).comp_hasFDerivAt u h0
  have hfr : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ frunc x)
      (fruncCLM (n := n)) u :=
    (fruncCLM (n := n)).hasFDerivAt
  convert hinv.smul hfr using 1
  ext d i
  simp only [smul_apply, add_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
    fruncCLM_apply, headCoordCLM_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply,
    smul_eq_mul, frunc_normalizeVec]
  field_simp [hu]
  ring

private theorem norm_toEuclideanCLM_conj_unitary {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U M)‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ := by
  have hisom : ∀ (V : Matrix.unitaryGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)),
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (V : Matrix (Fin n) (Fin n) ℝ) x‖ = ‖x‖ := fun V x ↦ by
    have hsq :
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (V : Matrix (Fin n) (Fin n) ℝ) x‖ ^ 2 = ‖x‖ ^ 2 := by
      have hV : (V : Matrix (Fin n) (Fin n) ℝ)ᵀ * (V : Matrix (Fin n) (Fin n) ℝ) = 1 := by
        simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Unitary.coe_star_mul_self V
      rw [← real_inner_self_eq_norm_sq, Matrix.inner_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM,
        Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hV, Matrix.vecMul_one,
        ← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
      rfl
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) (V : Matrix (Fin n) (Fin n) ℝ) x),
      norm_nonneg x]
  have hle : ∀ (V : Matrix.unitaryGroup (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
          (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) V A)‖ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := fun V A ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hmul : Matrix.toEuclideanCLM (𝕜 := ℝ)
          (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) V A) x =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
          (Matrix.toEuclideanCLM (𝕜 := ℝ) A
            (Matrix.toEuclideanCLM (𝕜 := ℝ) ((star V : Matrix.unitaryGroup (Fin n) ℝ) :
              Matrix (Fin n) (Fin n) ℝ) x)) := by
      simp [Unitary.conjStarAlgAut_apply, map_mul]
    rw [hmul, hisom V]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A
            (Matrix.toEuclideanCLM (𝕜 := ℝ) ((star V : Matrix.unitaryGroup (Fin n) ℝ) :
              Matrix (Fin n) (Fin n) ℝ) x)‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ *
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((star V : Matrix.unitaryGroup (Fin n) ℝ) :
              Matrix (Fin n) (Fin n) ℝ) x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖x‖ := by rw [hisom (star V)]
  refine le_antisymm (hle U M) ?_
  have hback : M = Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) (star U)
      (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U M) := by
    rw [← Unitary.conjStarAlgAut_mul_apply]
    simp
  conv_lhs => rw [hback]
  exact hle (star U) _

private theorem pi_norm_eq_sup'_of_nonneg {n : ℕ} [NeZero n] {d : Fin n → ℝ}
    (hd : ∀ i, 0 ≤ d i) :
    ‖d‖ = Finset.univ.sup' Finset.univ_nonempty d := by
  refine le_antisymm ?_ ?_
  · have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty d :=
      (hd 0).trans (Finset.le_sup' d (Finset.mem_univ 0))
    refine (pi_norm_le_iff_of_nonneg hsup_nn).mpr fun i ↦ ?_
    rw [Real.norm_of_nonneg (hd i)]
    exact Finset.le_sup' d (Finset.mem_univ i)
  · refine Finset.sup'_le Finset.univ_nonempty d fun i _ ↦ ?_
    rw [← Real.norm_of_nonneg (hd i)]
    exact norm_le_pi_norm d i

end Helpers

variable {V : Type*} [MeasurableSpace V] {n : ℕ}

/-! ### Hessian Conditioning and Spectral Shift -/

section HessianConditioning

/-- Definitional equation for the reduced Hessian matrix `reducedHessian`. -/
theorem reducedHessian_def (μ : Measure V)
    (m : V → EuclideanSpace ℝ (Fin (n + 1))) (m₀ γ : ℝ)
    (β : EuclideanSpace ℝ (Fin n)) :
    reducedHessian μ m m₀ γ β =
      let Z := ∫ v, Real.exp ⟪β, frunc (m v)⟫ ∂μ
      let μm := Z⁻¹ • ∫ v, Real.exp ⟪β, frunc (m v)⟫ • frunc (m v) ∂μ
      Matrix.of (fun i j ↦
        m₀⁻¹ * (Z⁻¹ * (∫ v, Real.exp ⟪β, frunc (m v)⟫ * (frunc (m v) i * frunc (m v) j) ∂μ) -
          μm i * μm j)) + γ • (1 : Matrix (Fin n) (Fin n) ℝ) := rfl

/-- Additive decomposition `Ĥ^γ(β) = Ĥ^0(β) + γ I` of the reduced Hessian. -/
theorem reducedHessian_eq_zero_add (μ : Measure V)
    (m : V → EuclideanSpace ℝ (Fin (n + 1))) (m₀ γ : ℝ)
    (β : EuclideanSpace ℝ (Fin n)) :
    reducedHessian μ m m₀ γ β =
      reducedHessian μ m m₀ 0 β + γ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  simp only [reducedHessian_def, zero_smul, add_zero]

/-- The reduced Hessian matrix `Ĥ^γ(β)` is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_reducedHessian (μ : Measure V)
    (m : V → EuclideanSpace ℝ (Fin (n + 1))) (m₀ γ : ℝ)
    (β : EuclideanSpace ℝ (Fin n)) :
    (reducedHessian μ m m₀ γ β).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, reducedHessian_def, Matrix.add_apply,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  congr 1
  · set μm : EuclideanSpace ℝ (Fin n) :=
      (∫ v, Real.exp ⟪β, frunc (m v)⟫ ∂μ)⁻¹ • ∫ v, Real.exp ⟪β, frunc (m v)⟫ • frunc (m v) ∂μ
    have hmul : (fun v ↦ Real.exp ⟪β, frunc (m v)⟫ * (frunc (m v) j * frunc (m v) i)) =
        fun v ↦ Real.exp ⟪β, frunc (m v)⟫ * (frunc (m v) i * frunc (m v) j) := by
      ext v; ring
    rw [hmul, mul_comm (μm j) (μm i)]
  · congr 1
    by_cases hij : j = i
    · subst hij; rfl
    · simp [hij, Ne.symm hij]

/-- Variance quadratic-form identity for the unregularized reduced Hessian `Ĥ^0(β)`. -/
theorem reducedHessian_zero_dotProduct_mulVec {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    (m₀ : ℝ) (β : EuclideanSpace ℝ (Fin n)) (x : Fin n → ℝ) :
    x ⬝ᵥ (reducedHessian μ m m₀ 0 β) *ᵥ x =
      m₀⁻¹ * (∫ v, Real.exp ⟪β, frunc (m v)⟫ ∂μ)⁻¹ *
        ∫ v, Real.exp ⟪β, frunc (m v)⟫ *
          (⟪WithLp.toLp 2 x, frunc (m v)⟫ -
            ⟪WithLp.toLp 2 x, (∫ v', Real.exp ⟪β, frunc (m v')⟫ ∂μ)⁻¹ •
              ∫ v', Real.exp ⟪β, frunc (m v')⟫ • frunc (m v') ∂μ⟫) ^ 2 ∂μ := by
  set Z : ℝ := ∫ v, Real.exp ⟪β, frunc (m v)⟫ ∂μ
  set M : EuclideanSpace ℝ (Fin n) := ∫ v, Real.exp ⟪β, frunc (m v)⟫ • frunc (m v) ∂μ
  set μm : EuclideanSpace ℝ (Fin n) := Z⁻¹ • M
  set xE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hZ : 0 < Z := integral_exp_inner_frunc_pos (μ := μ) hm_meas hm_bdd β
  have h1_int : Integrable (fun v ↦ Real.exp ⟪β, frunc (m v)⟫ * ⟪xE, frunc (m v)⟫) μ := by
    have hcomp := (innerSL ℝ xE).integrable_comp
      (integrable_exp_inner_frunc_smul (μ := μ) hm_meas hm_bdd β)
    convert hcomp using 1
    ext v; simp
  have h1_val : ∫ v, Real.exp ⟪β, frunc (m v)⟫ * ⟪xE, frunc (m v)⟫ ∂μ = ⟪xE, M⟫ := by
    have hcomm := ContinuousLinearMap.integral_comp_comm (innerSL ℝ xE)
      (integrable_exp_inner_frunc_smul (μ := μ) hm_meas hm_bdd β)
    simpa [M] using hcomm
  have h2_eq : (fun v ↦ Real.exp ⟪β, frunc (m v)⟫ * ⟪xE, frunc (m v)⟫ ^ 2) =
      fun v ↦ ∑ i : Fin n, ∑ j : Fin n,
        x i * x j * (Real.exp ⟪β, frunc (m v)⟫ * (frunc (m v) i * frunc (m v) j)) := by
    ext v
    have hinx : ⟪xE, frunc (m v)⟫ = ∑ i : Fin n, x i * frunc (m v) i := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [xE, mul_comm]
    rw [hinx, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2_int : Integrable (fun v ↦ Real.exp ⟪β, frunc (m v)⟫ * ⟪xE, frunc (m v)⟫ ^ 2) μ := by
    rw [h2_eq]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (integrable_exp_inner_frunc_mul_coord (μ := μ) hm_meas hm_bdd β i j).const_mul _
  have h2_val : ∫ v, Real.exp ⟪β, frunc (m v)⟫ * ⟪xE, frunc (m v)⟫ ^ 2 ∂μ =
      ∑ i : Fin n, ∑ j : Fin n, x i * x j *
        ∫ v, Real.exp ⟪β, frunc (m v)⟫ * (frunc (m v) i * frunc (m v) j) ∂μ := by
    rw [h2_eq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (integrable_exp_inner_frunc_mul_coord (μ := μ) hm_meas hm_bdd β i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦
      (integrable_exp_inner_frunc_mul_coord (μ := μ) hm_meas hm_bdd β i j).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hexp : (fun v ↦ Real.exp ⟪β, frunc (m v)⟫ * (⟪xE, frunc (m v)⟫ - ⟪xE, μm⟫) ^ 2) =
      fun v ↦ (Real.exp ⟪β, frunc (m v)⟫ * ⟪xE, frunc (m v)⟫ ^ 2 -
        (2 * ⟪xE, μm⟫) * (Real.exp ⟪β, frunc (m v)⟫ * ⟪xE, frunc (m v)⟫)) +
        ⟪xE, μm⟫ ^ 2 * Real.exp ⟪β, frunc (m v)⟫ := by
    ext v; ring
  have h0_int : Integrable (fun v ↦ ⟪xE, μm⟫ ^ 2 * Real.exp ⟪β, frunc (m v)⟫) μ :=
    (integrable_exp_inner_frunc (μ := μ) hm_meas hm_bdd β).const_mul _
  have h12_int : Integrable
      (fun v ↦ Real.exp ⟪β, frunc (m v)⟫ * ⟪xE, frunc (m v)⟫ ^ 2 -
        (2 * ⟪xE, μm⟫) * (Real.exp ⟪β, frunc (m v)⟫ * ⟪xE, frunc (m v)⟫)) μ :=
    h2_int.sub (h1_int.const_mul _)
  have hrhs_int : ∫ v, Real.exp ⟪β, frunc (m v)⟫ * (⟪xE, frunc (m v)⟫ - ⟪xE, μm⟫) ^ 2 ∂μ =
      (∑ i : Fin n, ∑ j : Fin n, x i * x j *
        ∫ v, Real.exp ⟪β, frunc (m v)⟫ * (frunc (m v) i * frunc (m v) j) ∂μ) -
        Z * ⟪xE, μm⟫ ^ 2 := by
    rw [hexp, integral_add h12_int h0_int,
      integral_sub h2_int (h1_int.const_mul _), integral_const_mul, integral_const_mul,
      h2_val, h1_val]
    have hM_eq : ⟪xE, M⟫ = Z * ⟪xE, μm⟫ := by
      simp only [μm, inner_smul_right]; field_simp [hZ.ne']
    rw [hM_eq]; ring
  rw [hrhs_int]
  have hμm_sq : ⟪xE, μm⟫ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, x i * x j * (μm i * μm j) := by
    have hin : ⟪xE, μm⟫ = ∑ i : Fin n, x i * μm i := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [xE, mul_comm]
    rw [hin, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hlhs : x ⬝ᵥ (reducedHessian μ m m₀ 0 β) *ᵥ x =
      m₀⁻¹ * (Z⁻¹ * (∑ i : Fin n, ∑ j : Fin n, x i * x j *
        ∫ v, Real.exp ⟪β, frunc (m v)⟫ * (frunc (m v) i * frunc (m v) j) ∂μ) - ⟪xE, μm⟫ ^ 2) := by
    rw [hμm_sq, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, reducedHessian_def, zero_smul, add_zero,
      Matrix.of_apply]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [Z, M, μm]; ring
  rw [hlhs]; field_simp [hZ.ne']

/-- The unregularized reduced Hessian `Ĥ^0(β)` is positive semidefinite. -/
theorem reducedHessian_zero_posSemidef {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (β : EuclideanSpace ℝ (Fin n)) :
    (reducedHessian μ m m₀ 0 β).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_reducedHessian μ m m₀ 0 β, fun x ↦ ?_⟩
  simp only [star_trivial]
  rw [reducedHessian_zero_dotProduct_mulVec (μ := μ) hm_meas hm_bdd m₀ β x]
  have hZ := integral_exp_inner_frunc_pos (μ := μ) hm_meas hm_bdd β
  refine mul_nonneg (mul_nonneg (inv_nonneg.mpr hm₀.le) (inv_nonneg.mpr hZ.le)) ?_
  exact integral_nonneg fun v ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

/-- Quadratic lower bound `γ ‖x‖² ≤ ⟪x, Ĥ^γ(β) x⟫` for the reduced Hessian. -/
theorem gamma_mul_norm_sq_le_inner_reducedHessian {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (γ : ℝ)
    (β x : EuclideanSpace ℝ (Fin n)) :
    γ * ‖x‖ ^ 2 ≤ ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (reducedHessian μ m m₀ γ β) x⟫ := by
  rw [reducedHessian_eq_zero_add, map_add, map_smul, map_one, add_apply,
    smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, inner_add_right,
    inner_smul_right, real_inner_self_eq_norm_sq, Matrix.inner_toEuclideanCLM]
  have hpsd :=
    (reducedHessian_zero_posSemidef (μ := μ) hm_meas hm_bdd hm₀ β).dotProduct_mulVec_nonneg x.ofLp
  simp only [star_trivial] at hpsd
  linarith

/-- For `γ > 0`, the reduced Hessian `Ĥ^γ(β)` is positive definite. -/
theorem reducedHessian_posDef {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) {γ : ℝ} (hγ : 0 < γ)
    (β : EuclideanSpace ℝ (Fin n)) :
    (reducedHessian μ m m₀ γ β).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_reducedHessian μ m m₀ γ β, fun x hx ↦ ?_⟩
  simp only [star_trivial]
  let xE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hxE : xE ≠ 0 := fun h ↦ hx (congrArg WithLp.ofLp h)
  have hlb := gamma_mul_norm_sq_le_inner_reducedHessian (μ := μ) hm_meas hm_bdd hm₀ γ β xE
  rw [Matrix.inner_toEuclideanCLM] at hlb
  have hpos : 0 < γ * ‖xE‖ ^ 2 := mul_pos hγ (sq_pos_of_pos (norm_pos_iff.mpr hxE))
  exact lt_of_lt_of_le hpos hlb

private theorem reducedHessian_eq_conj_diagonal (μ : Measure V)
    (m : V → EuclideanSpace ℝ (Fin (n + 1))) (m₀ γ : ℝ)
    (β : EuclideanSpace ℝ (Fin n)) :
    reducedHessian μ m m₀ γ β =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)
        (isHermitian_reducedHessian μ m m₀ 0 β).eigenvectorUnitary
        (Matrix.diagonal
          (fun j ↦ (isHermitian_reducedHessian μ m m₀ 0 β).eigenvalues j + γ)) := by
  set h0 := isHermitian_reducedHessian μ m m₀ 0 β
  rw [reducedHessian_eq_zero_add]
  conv_lhs => rw [h0.spectral_theorem]
  have hdiagγ : Matrix.diagonal (fun _ : Fin n ↦ γ) = γ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j; simp [Matrix.diagonal, Matrix.one_apply]
  have h1 : γ • (1 : Matrix (Fin n) (Fin n) ℝ) =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) h0.eigenvectorUnitary
        (Matrix.diagonal (fun _ : Fin n ↦ γ)) := by
    rw [hdiagγ, map_smul, map_one]
  rw [h1, ← map_add, ← Matrix.diagonal_add]
  rfl

/-- Spectral shift: adding `γ I` shifts every eigenvalue of the reduced Hessian by `+ γ`. -/
theorem eigenvalues_reducedHessian_eq (μ : Measure V)
    (m : V → EuclideanSpace ℝ (Fin (n + 1))) (m₀ γ : ℝ)
    (β : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (isHermitian_reducedHessian μ m m₀ γ β).eigenvalues i =
      (isHermitian_reducedHessian μ m m₀ 0 β).eigenvalues i + γ := by
  set h0 := isHermitian_reducedHessian μ m m₀ 0 β
  set hγ := isHermitian_reducedHessian μ m m₀ γ β
  set d : Fin n → ℝ := fun j ↦ h0.eigenvalues j + γ
  have hchar : (reducedHessian μ m m₀ γ β).charpoly =
      ∏ j : Fin n, (Polynomial.X - Polynomial.C (d j)) := by
    rw [reducedHessian_eq_conj_diagonal, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm,
      ← mul_assoc]
    simp [Matrix.charpoly_diagonal, d]
  have hroots : (reducedHessian μ m m₀ γ β).charpoly.roots =
      Multiset.map (fun j : Fin (Fintype.card (Fin n)) ↦ h0.eigenvalues₀ j + γ)
        Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, d,
        Matrix.IsHermitian.eigenvalues]
      have hcomp : (fun j : Fin n ↦
          h0.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm j) + γ) =
          (fun k : Fin (Fintype.card (Fin n)) ↦ h0.eigenvalues₀ k + γ) ∘
            (Fintype.equivOfCardEq (Fintype.card_fin _)).symm := rfl
      rw [hcomp, ← Multiset.map_map]
      simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hanti : Antitone (fun j : Fin (Fintype.card (Fin n)) ↦ h0.eigenvalues₀ j + γ) :=
    fun a b hab ↦ by linarith [h0.eigenvalues₀_antitone hab]
  have hlist : List.ofFn hγ.eigenvalues₀ =
      List.ofFn (fun j : Fin (Fintype.card (Fin n)) ↦ h0.eigenvalues₀ j + γ) := by
    rw [← hγ.sort_roots_charpoly_eq_eigenvalues₀, hroots, Multiset.map_map]
    simp only [Function.comp_def, RCLike.re_to_real, Fin.univ_val_map, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hanti.sortedGE_ofFn
  have heq0 : hγ.eigenvalues₀ = fun j ↦ h0.eigenvalues₀ j + γ := List.ofFn_inj.mp hlist
  simp only [Matrix.IsHermitian.eigenvalues, heq0]

/-- Exact `L²` operator norm of `reducedHessian` for `γ > 0`. -/
theorem opNorm_toEuclideanCLM_reducedHessian {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    [NeZero n] {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) {γ : ℝ} (hγ : 0 < γ)
    (β : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (reducedHessian μ m m₀ γ β)‖ =
      Finset.univ.sup' Finset.univ_nonempty
        (isHermitian_reducedHessian μ m m₀ 0 β).eigenvalues + γ := by
  open scoped Matrix.Norms.L2Operator in
  have hpsd := reducedHessian_zero_posSemidef (μ := μ) hm_meas hm_bdd hm₀ β
  set h0 := isHermitian_reducedHessian μ m m₀ 0 β
  set d : Fin n → ℝ := fun i ↦ h0.eigenvalues i + γ
  rw [reducedHessian_eq_conj_diagonal, norm_toEuclideanCLM_conj_unitary,
    Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_diagonal,
    pi_norm_eq_sup'_of_nonneg (fun i ↦ add_nonneg (hpsd.eigenvalues_nonneg i) hγ.le)]
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le Finset.univ_nonempty d fun i _ ↦ by
      linarith [Finset.le_sup' h0.eigenvalues (Finset.mem_univ i)]
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty h0.eigenvalues
    rw [hi₀]
    exact Finset.le_sup' d (Finset.mem_univ i₀)

/-- Exact `L²` operator norm of the inverse of `reducedHessian` for `γ > 0`. -/
theorem opNorm_ringInverse_toEuclideanCLM_reducedHessian {μ : Measure V} [IsFiniteMeasure μ]
    [NeZero μ] [NeZero n] {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) {γ : ℝ} (hγ : 0 < γ)
    (β : EuclideanSpace ℝ (Fin n)) :
    ‖Ring.inverse (Matrix.toEuclideanCLM (𝕜 := ℝ) (reducedHessian μ m m₀ γ β))‖ =
      (Finset.univ.inf' Finset.univ_nonempty
        (isHermitian_reducedHessian μ m m₀ 0 β).eigenvalues + γ)⁻¹ := by
  open scoped Matrix.Norms.L2Operator in
  have hpsd := reducedHessian_zero_posSemidef (μ := μ) hm_meas hm_bdd hm₀ β
  set h0 := isHermitian_reducedHessian μ m m₀ 0 β
  set U := h0.eigenvectorUnitary
  set d : Fin n → ℝ := fun i ↦ h0.eigenvalues i + γ
  set dinv : Fin n → ℝ := fun i ↦ (h0.eigenvalues i + γ)⁻¹
  have hd_pos : ∀ i, 0 < d i := fun i ↦ add_pos_of_nonneg_of_pos (hpsd.eigenvalues_nonneg i) hγ
  have hdiag := reducedHessian_eq_conj_diagonal μ m m₀ γ β
  set Binv : Matrix (Fin n) (Fin n) ℝ :=
    Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U (Matrix.diagonal dinv)
  have hmul1 : reducedHessian μ m m₀ γ β * Binv = 1 := by
    rw [hdiag, ← map_mul, Matrix.diagonal_mul_diagonal]
    have hdd : (fun i ↦ d i * dinv i) = fun _ ↦ (1 : ℝ) := by
      ext i; exact mul_inv_cancel₀ (hd_pos i).ne'
    rw [hdd, Matrix.diagonal_one, map_one]
  have hmul2 : Binv * reducedHessian μ m m₀ γ β = 1 := by
    rw [hdiag, ← map_mul, Matrix.diagonal_mul_diagonal]
    have hdd : (fun i ↦ dinv i * d i) = fun _ ↦ (1 : ℝ) := by
      ext i; exact inv_mul_cancel₀ (hd_pos i).ne'
    rw [hdd, Matrix.diagonal_one, map_one]
  let u : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ :=
    { val := Matrix.toEuclideanCLM (𝕜 := ℝ) (reducedHessian μ m m₀ γ β)
      inv := Matrix.toEuclideanCLM (𝕜 := ℝ) Binv
      val_inv := by rw [← map_mul, hmul1, map_one]
      inv_val := by rw [← map_mul, hmul2, map_one] }
  have hinv_eq : Ring.inverse (Matrix.toEuclideanCLM (𝕜 := ℝ) (reducedHessian μ m m₀ γ β)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) Binv := Ring.inverse_unit u
  rw [hinv_eq, norm_toEuclideanCLM_conj_unitary, Matrix.l2_opNorm_toEuclideanCLM,
    Matrix.l2_opNorm_diagonal, pi_norm_eq_sup'_of_nonneg (fun i ↦ inv_nonneg.mpr (hd_pos i).le)]
  have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty h0.eigenvalues + γ := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty h0.eigenvalues
    rw [hi₀]; exact hd_pos i₀
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty dinv fun i _ ↦ ?_
    exact inv_anti₀ hinf_pos (by linarith [Finset.inf'_le h0.eigenvalues (Finset.mem_univ i)])
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty h0.eigenvalues
    rw [hi₀]
    exact Finset.le_sup' dinv (Finset.mem_univ i₀)

/-- Exact condition number formula for the regularized reduced Hessian `Ĥ^γ(β)` when `γ > 0`. -/
theorem conditionNumber_reducedHessian_eq {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    [NeZero n] {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) {γ : ℝ} (hγ : 0 < γ)
    (β : EuclideanSpace ℝ (Fin n)) :
    TauCeti.conditionNumber (Matrix.toEuclideanCLM (𝕜 := ℝ) (reducedHessian μ m m₀ γ β)) =
      (Finset.univ.sup' Finset.univ_nonempty
          (isHermitian_reducedHessian μ m m₀ 0 β).eigenvalues + γ) /
        (Finset.univ.inf' Finset.univ_nonempty
          (isHermitian_reducedHessian μ m m₀ 0 β).eigenvalues + γ) := by
  rw [TauCeti.conditionNumber_def,
    opNorm_toEuclideanCLM_reducedHessian (μ := μ) hm_meas hm_bdd hm₀ hγ β,
    opNorm_ringInverse_toEuclideanCLM_reducedHessian (μ := μ) hm_meas hm_bdd hm₀ hγ β,
    div_eq_mul_inv]

/-- Condition number upper bound `cond(Ĥ^γ(β)) ≤ 1 + γ⁻¹ λ_max(Ĥ^0(β))` for `γ > 0`. -/
theorem conditionNumber_reducedHessian_le {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    [NeZero n] {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) {γ : ℝ} (hγ : 0 < γ)
    (β : EuclideanSpace ℝ (Fin n)) :
    TauCeti.conditionNumber (Matrix.toEuclideanCLM (𝕜 := ℝ) (reducedHessian μ m m₀ γ β)) ≤
      1 + γ⁻¹ * Finset.univ.sup' Finset.univ_nonempty
        (isHermitian_reducedHessian μ m m₀ 0 β).eigenvalues := by
  rw [conditionNumber_reducedHessian_eq (μ := μ) hm_meas hm_bdd hm₀ hγ β]
  have hpsd := reducedHessian_zero_posSemidef (μ := μ) hm_meas hm_bdd hm₀ β
  set h0 := isHermitian_reducedHessian μ m m₀ 0 β
  have hinf_nn : 0 ≤ Finset.univ.inf' Finset.univ_nonempty h0.eigenvalues :=
    Finset.le_inf' Finset.univ_nonempty h0.eigenvalues fun i _ ↦ hpsd.eigenvalues_nonneg i
  have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty h0.eigenvalues :=
    (hpsd.eigenvalues_nonneg 0).trans (Finset.le_sup' h0.eigenvalues (Finset.mem_univ 0))
  have hden : γ ≤ Finset.univ.inf' Finset.univ_nonempty h0.eigenvalues + γ := by linarith
  have hle : (Finset.univ.sup' Finset.univ_nonempty h0.eigenvalues + γ) /
      (Finset.univ.inf' Finset.univ_nonempty h0.eigenvalues + γ) ≤
      (Finset.univ.sup' Finset.univ_nonempty h0.eigenvalues + γ) / γ :=
    div_le_div_of_nonneg_left (by linarith) hγ hden
  refine hle.trans_eq ?_
  field_simp [hγ.ne']
  ring

end HessianConditioning

/-! ### Multiplier Rescaling, Reduced Entropy Convexity, Smoothness, and Entropy Rescaling -/

section EntropyRescaling

/-- Multiplier rescaling identity linking `dualMin` at `u` (`u₀ > 0`) to `dualMin` at
`normalizeVec u`. -/
theorem dualMin_eq_normalized_add {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0) :
    dualMin μ m γ u =
      dualMin μ m γ (normalizeVec u) + consVec (Real.log (u 0) / m₀) 0 := by
  let shift := consVec (Real.log (u 0) / m₀) (0 : EuclideanSpace ℝ (Fin n))
  have hu_norm : 0 < (normalizeVec u) 0 := by
    rw [normalizeVec_zero_coord hu.ne']; exact zero_lt_one
  have hmin : IsMinOn (dualObj μ m γ u) Set.univ (dualMin μ m γ (normalizeVec u) + shift) := by
    intro α _
    have h1 := dualObj_scaling (μ := μ) hm₀ hm₀_eq γ hu (dualMin μ m γ (normalizeVec u))
    have h2 : dualObj μ m γ u α =
        u 0 * dualObj μ m γ (normalizeVec u) (α - shift) - u 0 * (Real.log (u 0) / m₀) := by
      simpa [shift] using dualObj_scaling (μ := μ) hm₀ hm₀_eq γ hu (α - shift)
    have hbar := dualMin_spec (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu_norm (mem_univ (α - shift))
    have hmul := mul_le_mul_of_nonneg_left hbar hu.le
    change dualObj μ m γ u (dualMin μ m γ (normalizeVec u) + shift) ≤ dualObj μ m γ u α
    linarith
  exact (dualMin_unique (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu hmin).symm

/-- The fruncated component of `dualMin μ m γ u` coincides with `reducedDualMin` at the
normalized fruncated moment. -/
theorem frunc_dualMin_eq_reducedDualMin {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0) :
    frunc (dualMin μ m γ u) = reducedDualMin μ m m₀ γ (frunc (normalizeVec u)) := by
  rw [dualMin_eq_normalized_add (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu, frunc_add,
    frunc_consVec, add_zero,
    dualMin_normalized_eq_consVec (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ
      (normalizeVec_zero_coord hu.ne'),
    frunc_consVec]

/-- The zeroth component of `dualMin μ m γ u` equals `ϑ(β_{u_#/u₀}^γ) + (log u₀) / m₀`. -/
theorem dualMin_zero_eq_theta_add {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0) :
    dualMin μ m γ u 0 =
      thetaMap μ m m₀ (reducedDualMin μ m m₀ γ (frunc (normalizeVec u))) +
        Real.log (u 0) / m₀ := by
  rw [dualMin_eq_normalized_add (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu]
  simp only [PiLp.add_apply, consVec_zero]
  rw [dualMin_normalized_eq_consVec (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ
    (normalizeVec_zero_coord hu.ne'), consVec_zero]

/-- The reduced dual potential whose Fenchel conjugate is `reducedEntropy`. -/
noncomputable def reducedDualPotential (μ : Measure V)
    (m : V → EuclideanSpace ℝ (Fin (n + 1))) (m₀ γ : ℝ)
    (β : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 / m₀ + (1 / m₀) * (Real.log m₀ + Real.log (∫ v, Real.exp ⟪β, frunc (m v)⟫ ∂μ)) +
    (γ / 2) * ‖β‖ ^ 2

theorem reducedDualPotential_def (μ : Measure V)
    (m : V → EuclideanSpace ℝ (Fin (n + 1))) (m₀ γ : ℝ)
    (β : EuclideanSpace ℝ (Fin n)) :
    reducedDualPotential μ m m₀ γ β =
      1 / m₀ + (1 / m₀) * (Real.log m₀ + Real.log (∫ v, Real.exp ⟪β, frunc (m v)⟫ ∂μ)) +
        (γ / 2) * ‖β‖ ^ 2 := rfl

theorem reducedDualObj_eq_potential_sub_inner {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    (γ : ℝ) (w β : EuclideanSpace ℝ (Fin n)) :
    reducedDualObj μ m m₀ γ w β = reducedDualPotential μ m m₀ γ β - ⟪β, w⟫ := by
  rw [reducedDualObj_eq (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq γ w β, reducedDualPotential_def]
  ring

/-- Gradient of `reducedDualPotential` equals `psiMap`. -/
theorem hasGradientAt_reducedDualPotential {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    (γ : ℝ) (β : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (reducedDualPotential μ m m₀ γ) (psiMap μ m m₀ γ β) β := by
  have hfun : reducedDualPotential μ m m₀ γ = reducedDualObj μ m m₀ γ 0 := by
    ext x
    rw [reducedDualObj_eq_potential_sub_inner (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq γ 0 x,
      inner_zero_right, sub_zero]
  rw [hfun]
  simpa using hasGradientAt_reducedDualObj (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq γ 0 β

/-- Fenchel conjugate representation of `reducedEntropy` as the conjugate of
`reducedDualPotential`. -/
theorem reducedEntropy_eq_fenchelConjugate {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) (w : EuclideanSpace ℝ (Fin n)) :
    ((reducedEntropy μ m m₀ γ w : ℝ) : EReal) =
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun β ↦ (reducedDualPotential μ m m₀ γ β : EReal)) w := by
  have hsub : ∀ β : EuclideanSpace ℝ (Fin n),
      (((innerₗ (EuclideanSpace ℝ (Fin n)) β w : ℝ) : EReal) -
        (reducedDualPotential μ m m₀ γ β : EReal)) =
        ((-reducedDualObj μ m m₀ γ w β : ℝ) : EReal) := fun β ↦ by
    rw [← EReal.coe_sub, innerₗ_apply_apply,
      reducedDualObj_eq_potential_sub_inner (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq γ w β]
    congr 1; ring
  refine le_antisymm ?_ ?_
  · rw [reducedEntropy_def, ← hsub (reducedDualMin μ m m₀ γ w)]
    exact TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun β ↦ (reducedDualPotential μ m m₀ γ β : EReal)) (reducedDualMin μ m m₀ γ w) w
  · refine TauCeti.fenchelConjugate_le (innerₗ (EuclideanSpace ℝ (Fin n))) fun β ↦ ?_
    rw [hsub β, reducedEntropy_def, EReal.coe_le_coe_iff]
    exact neg_le_neg
      (reducedDualMin_spec (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ w (mem_univ β))

/-- Strict convexity of the reduced entropy `reducedEntropy` on `ℝⁿ` for `γ > 0`. -/
theorem strictConvexOn_reducedEntropy {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) :
    StrictConvexOn ℝ Set.univ (reducedEntropy μ m m₀ γ) := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ hne a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set w := a • w₁ + b • w₂
  set β₁ := reducedDualMin μ m m₀ γ w₁
  set β₂ := reducedDualMin μ m m₀ γ w₂
  set βt := reducedDualMin μ m m₀ γ w
  have hβ12 : β₁ ≠ β₂ := fun heq ↦ hne <| by
    rw [← psiMap_reducedDualMin (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ w₁,
      ← psiMap_reducedDualMin (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ w₂]
    exact congrArg (psiMap μ m m₀ γ) heq
  have hle : ∀ (z β : EuclideanSpace ℝ (Fin n)),
      ⟪β, z⟫ - reducedDualPotential μ m m₀ γ β ≤ reducedEntropy μ m m₀ γ z := fun z β ↦ by
    have hmin : reducedDualObj μ m m₀ γ z (reducedDualMin μ m m₀ γ z) ≤
        reducedDualObj μ m m₀ γ z β :=
      reducedDualMin_spec (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ z (mem_univ β)
    rw [reducedDualObj_eq_potential_sub_inner (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq γ z β] at hmin
    rw [reducedEntropy_def]
    linarith
  have hlt : ∀ (z β : EuclideanSpace ℝ (Fin n)), β ≠ reducedDualMin μ m m₀ γ z →
      ⟪β, z⟫ - reducedDualPotential μ m m₀ γ β < reducedEntropy μ m m₀ γ z := fun z β hβne ↦ by
    refine lt_of_le_of_ne (hle z β) fun heq ↦ hβne ?_
    refine reducedDualMin_unique (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ z β fun β' _ ↦ ?_
    have hmin : reducedDualObj μ m m₀ γ z (reducedDualMin μ m m₀ γ z) ≤
        reducedDualObj μ m m₀ γ z β' :=
      reducedDualMin_spec (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ z (mem_univ β')
    rw [reducedEntropy_def] at heq
    change reducedDualObj μ m m₀ γ z β ≤ reducedDualObj μ m m₀ γ z β'
    rw [reducedDualObj_eq_potential_sub_inner (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq γ z β]
    linarith
  have hwt : reducedEntropy μ m m₀ γ w =
      a * (⟪βt, w₁⟫ - reducedDualPotential μ m m₀ γ βt) +
        b * (⟪βt, w₂⟫ - reducedDualPotential μ m m₀ γ βt) := by
    rw [reducedEntropy_def,
      reducedDualObj_eq_potential_sub_inner (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq γ w βt]
    simp only [w, inner_add_right, inner_smul_right]
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]; ring
  rw [hwt]
  by_cases h1 : βt = β₁
  · have h2 : βt ≠ β₂ := h1 ▸ hβ12
    nlinarith [hle w₁ βt, hlt w₂ βt h2]
  · nlinarith [hlt w₁ βt h1, hle w₂ βt]

/-- Left-inverse property `reducedDualMin (psiMap β) = β` for `γ > 0`. -/
theorem reducedDualMin_psiMap {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) (β : EuclideanSpace ℝ (Fin n)) :
    reducedDualMin μ m m₀ γ (psiMap μ m m₀ γ β) = β := by
  have hgrad : HasGradientAt (reducedDualObj μ m m₀ γ (psiMap μ m m₀ γ β)) 0 β := by
    simpa [sub_self] using
      hasGradientAt_reducedDualObj (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq γ (psiMap μ m m₀ γ β) β
  have hmin : IsMinOn (reducedDualObj μ m m₀ γ (psiMap μ m m₀ γ β)) Set.univ β :=
    isMinOn_of_convexOn_hasGradientAt_zero
      (strictConvexOn_reducedDualObj (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ _).convexOn hgrad
  exact (reducedDualMin_unique (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ _ β hmin).symm

/-- Strict Fréchet differentiability of `reducedDualMin` with derivative `(Ĥ^γ(β_w^γ))⁻¹`. -/
theorem hasStrictFDerivAt_reducedDualMin {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) (w : EuclideanSpace ℝ (Fin n)) :
    HasStrictFDerivAt (reducedDualMin μ m m₀ γ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (reducedHessian μ m m₀ γ (reducedDualMin μ m m₀ γ w))⁻¹) w := by
  set β := reducedDualMin μ m m₀ γ w
  set H := reducedHessian μ m m₀ γ β
  have hH_pd : H.PosDef := reducedHessian_posDef (μ := μ) hm_meas hm_bdd hm₀ hγ β
  have hH_det : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH_pd.isUnit
  have hmul_r : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hH_det
  have hmul_l : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hH_det
  let f' : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearEquiv :=
        { toLinearMap := (Matrix.toEuclideanCLM (𝕜 := ℝ) H).toLinearMap
          invFun := Matrix.toEuclideanCLM (𝕜 := ℝ) H⁻¹
          left_inv := fun x ↦ by
            change (Matrix.toEuclideanCLM (𝕜 := ℝ) H⁻¹ * Matrix.toEuclideanCLM (𝕜 := ℝ) H) x = x
            rw [← map_mul, hmul_l, map_one]; rfl
          right_inv := fun x ↦ by
            change (Matrix.toEuclideanCLM (𝕜 := ℝ) H * Matrix.toEuclideanCLM (𝕜 := ℝ) H⁻¹) x = x
            rw [← map_mul, hmul_r, map_one]; rfl }
      continuous_toFun := (Matrix.toEuclideanCLM (𝕜 := ℝ) H).continuous
      continuous_invFun := (Matrix.toEuclideanCLM (𝕜 := ℝ) H⁻¹).continuous }
  have hcoe : (f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) H := by ext x; rfl
  have hcoe_symm : (f'.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) H⁻¹ := by ext x; rfl
  have hstrict : HasStrictFDerivAt (psiMap μ m m₀ γ)
      (f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) β := by
    rw [hcoe]
    exact hasStrictFDerivAt_psiMap (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq γ β
  have hinv := hstrict.to_local_left_inverse
    (Eventually.of_forall fun x ↦
      reducedDualMin_psiMap (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ x)
  rw [hcoe_symm, psiMap_reducedDualMin (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ w] at hinv
  exact hinv

/-- Fréchet differentiability of `reducedDualMin` with derivative `(Ĥ^γ(β_w^γ))⁻¹`. -/
theorem hasFDerivAt_reducedDualMin {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) (w : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (reducedDualMin μ m m₀ γ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (reducedHessian μ m m₀ γ (reducedDualMin μ m m₀ γ w))⁻¹) w :=
  (hasStrictFDerivAt_reducedDualMin (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ w).hasFDerivAt

/-- Continuity of the reduced dual minimizer map `w ↦ β_w^γ` for `γ > 0`. -/
theorem continuous_reducedDualMin {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) :
    Continuous (reducedDualMin μ m m₀ γ) :=
  continuous_iff_continuousAt.mpr fun w ↦
    (hasFDerivAt_reducedDualMin (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ w).continuousAt

/-- Gradient formula `∇ ĥ^γ(w) = β_w^γ` for the reduced entropy when `γ > 0`. -/
theorem hasGradientAt_reducedEntropy {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) (w : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (reducedEntropy μ m m₀ γ) (reducedDualMin μ m m₀ γ w) w := by
  have hfun : reducedEntropy μ m m₀ γ =
      fun x ↦ ⟪reducedDualMin μ m m₀ γ x, x⟫ -
        reducedDualPotential μ m m₀ γ (reducedDualMin μ m m₀ γ x) := by
    ext x
    rw [reducedEntropy_def,
      reducedDualObj_eq_potential_sub_inner (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq γ x]
    ring
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  have hβ := hasFDerivAt_reducedDualMin (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ w
  have h1 := hβ.inner ℝ (hasFDerivAt_id w)
  have hΦ := (hasGradientAt_reducedDualPotential (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq γ
    (reducedDualMin μ m m₀ γ w)).hasFDerivAt
  have h2 := hΦ.comp w hβ
  have hsub : HasFDerivAt
      (fun x ↦ ⟪reducedDualMin μ m m₀ γ x, x⟫ -
        reducedDualPotential μ m m₀ γ (reducedDualMin μ m m₀ γ x)) _ w :=
    h1.sub h2
  refine hsub.congr_fderiv ?_
  ext d
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply,
    psiMap_reducedDualMin (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ w, id_eq]
  rw [real_inner_comm w]
  ring

/-- Twice continuous differentiability (`C²`) of the reduced entropy `reducedEntropy` for
`γ > 0`. -/
theorem contDiff_reducedEntropy {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) :
    ContDiff ℝ 2 (reducedEntropy μ m m₀ γ) := by
  have hβ_cont : Continuous (reducedDualMin μ m m₀ γ) :=
    continuous_reducedDualMin (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ
  have hH_cont : Continuous (fun w ↦ reducedHessian μ m m₀ γ (reducedDualMin μ m m₀ γ w)) :=
    (continuous_reducedHessian (μ := μ) hm_meas hm_bdd γ).comp hβ_cont
  have hH_det_ne : ∀ w, (reducedHessian μ m m₀ γ (reducedDualMin μ m m₀ γ w)).det ≠ 0 := fun w ↦
    (reducedHessian_posDef (μ := μ) hm_meas hm_bdd hm₀ hγ _).det_pos.ne'
  have hHinv_cont :
      Continuous (fun w ↦ (reducedHessian μ m m₀ γ (reducedDualMin μ m m₀ γ w))⁻¹) := by
    have hinv_eq : (fun w ↦ (reducedHessian μ m m₀ γ (reducedDualMin μ m m₀ γ w))⁻¹) =
        fun w ↦ (reducedHessian μ m m₀ γ (reducedDualMin μ m m₀ γ w)).det⁻¹ •
          (reducedHessian μ m m₀ γ (reducedDualMin μ m m₀ γ w)).adjugate := by
      ext w i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hinv_eq]
    exact (hH_cont.matrix_det.inv₀ hH_det_ne).smul hH_cont.matrix_adjugate
  have h1 : ContDiff ℝ 1 (reducedDualMin μ m m₀ γ) := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun w ↦
      (hasFDerivAt_reducedDualMin (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ w).differentiableAt, ?_⟩
    have hf : fderiv ℝ (reducedDualMin μ m m₀ γ) =
        fun w ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
          (reducedHessian μ m m₀ γ (reducedDualMin μ m m₀ γ w))⁻¹ := by
      ext1 w
      exact (hasFDerivAt_reducedDualMin (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ w).fderiv
    rw [hf]
    exact continuous_toEuclideanCLM_comp hHinv_cont
  have hdiff : Differentiable ℝ (reducedEntropy μ m m₀ γ) := fun w ↦
    (hasGradientAt_reducedEntropy (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ w).differentiableAt
  have hfderiv : fderiv ℝ (reducedEntropy μ m m₀ γ) =
      fun w ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap
        (reducedDualMin μ m m₀ γ w) := by
    ext1 w
    exact (hasGradientAt_reducedEntropy (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ w)
      |>.hasFDerivAt.fderiv
  have h2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (reducedEntropy μ m m₀ γ) := by
    rw [contDiff_succ_iff_fderiv]
    refine ⟨hdiff, by simp, ?_⟩
    rw [hfderiv]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.contDiff
      |>.comp h1
  have h11 : ((1 : WithTop ℕ∞) + 1) = 2 := by norm_num
  rwa [h11] at h2

/-- Full entropy rescaling identity `h^γ(u) = u₀ ĥ^γ(u_# / u₀) + (u₀ / m₀) log u₀` for
`u₀ > 0` and `γ > 0`. -/
theorem partRegEntropy_eq_rescale {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0) :
    partRegEntropy μ m γ u =
      u 0 * reducedEntropy μ m m₀ γ (frunc (normalizeVec u)) +
        (u 0 / m₀) * Real.log (u 0) := by
  rw [partRegEntropy_def,
    dualMin_eq_normalized_add (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu,
    dualObj_scaling (μ := μ) hm₀ hm₀_eq γ hu (dualMin μ m γ (normalizeVec u)),
    dualObj_min_eq_reducedDualObj_min (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ
      (normalizeVec_zero_coord hu.ne'),
    reducedEntropy_def]
  ring

/-- Equality `h^γ(u / u₀) = ĥ^γ(u_# / u₀)` for `u₀ > 0` and `γ > 0`. -/
theorem partRegEntropy_normalizeVec_eq_reducedEntropy {μ : Measure V} [IsFiniteMeasure μ]
    [NeZero μ] {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0) :
    partRegEntropy μ m γ (normalizeVec u) =
      reducedEntropy μ m m₀ γ (frunc (normalizeVec u)) :=
  partRegEntropy_normalized_eq_reducedEntropy (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ
    (normalizeVec_zero_coord hu.ne')

end EntropyRescaling

/-! ### General Perspective Extension Theorems -/

section PerspectiveExtension

/-- Perspective extension `u ↦ u₀ ĥ(u_# / u₀) + (u₀ / m₀) log u₀` of a reduced entropy function
`ĥ : ℝⁿ → ℝ` to the half-space `{u ∈ ℝⁿ⁺¹ : u₀ > 0}`. -/
noncomputable def perspectiveEntropy (m₀ : ℝ) (hHat : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  u 0 * hHat (frunc (normalizeVec u)) + (u 0 / m₀) * Real.log (u 0)

theorem perspectiveEntropy_def (m₀ : ℝ) (hHat : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) :
    perspectiveEntropy m₀ hHat u =
      u 0 * hHat (frunc (normalizeVec u)) + (u 0 / m₀) * Real.log (u 0) := rfl

/-- Strict convexity of the perspective extension `perspectiveEntropy m₀ hHat` on `{u : u₀ > 0}`
whenever `m₀ > 0` and `hHat` is strictly convex on `ℝⁿ`. -/
theorem strictConvexOn_perspectiveEntropy {m₀ : ℝ} (hm₀ : 0 < m₀)
    {hHat : EuclideanSpace ℝ (Fin n) → ℝ} (hh : StrictConvexOn ℝ Set.univ hHat) :
    StrictConvexOn ℝ {u : EuclideanSpace ℝ (Fin (n + 1)) | 0 < u 0}
      (perspectiveEntropy m₀ hHat) := by
  have hconv_dom : Convex ℝ {u : EuclideanSpace ℝ (Fin (n + 1)) | 0 < u 0} := by
    intro u hu v hv a b ha hb hab
    change 0 < (a • u + b • v) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, one_mul, zero_add]; exact hv
    · linarith [mul_pos ha' hu, mul_nonneg hb hv.le]
  refine ⟨hconv_dom, fun u hu v hv hne a b ha hb hab ↦ ?_⟩
  simp only [mem_ofPred_eq] at hu hv
  simp only [perspectiveEntropy_def, smul_eq_mul]
  set z := a • u + b • v
  have hz : 0 < z 0 := by
    simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  set p := a * u 0 / z 0
  set q := b * v 0 / z 0
  have hp : 0 < p := div_pos (mul_pos ha hu) hz
  have hq : 0 < q := div_pos (mul_pos hb hv) hz
  have hpq : p + q = 1 := by
    dsimp only [p, q, z]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hz.ne']
  set w₁ := frunc (normalizeVec u)
  set w₂ := frunc (normalizeVec v)
  have hwz : frunc (normalizeVec z) = p • w₁ + q • w₂ := by
    ext i
    simp only [z, w₁, w₂, frunc_normalizeVec, frunc_add, frunc_smul, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, p, q]
    field_simp [hz.ne', hu.ne', hv.ne']
  have hlog_le : z 0 * Real.log (z 0) ≤
      a * (u 0 * Real.log (u 0)) + b * (v 0 * Real.log (v 0)) := by
    have hsc := Real.strictConvexOn_mul_log.convexOn.2 (le_of_lt hu) (le_of_lt hv) ha.le hb.le hab
    simpa [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hsc
  have hh_le : hHat (frunc (normalizeVec z)) ≤ p * hHat w₁ + q * hHat w₂ := by
    rw [hwz]
    simpa [smul_eq_mul] using hh.convexOn.2 (mem_univ w₁) (mem_univ w₂) hp.le hq.le hpq
  have hzp : z 0 * (p * hHat w₁ + q * hHat w₂) =
      a * (u 0 * hHat w₁) + b * (v 0 * hHat w₂) := by
    dsimp only [p, q]; field_simp [hz.ne']
  have hterm1_le : z 0 * hHat (frunc (normalizeVec z)) ≤
      a * (u 0 * hHat w₁) + b * (v 0 * hHat w₂) := by
    calc z 0 * hHat (frunc (normalizeVec z))
        ≤ z 0 * (p * hHat w₁ + q * hHat w₂) := mul_le_mul_of_nonneg_left hh_le hz.le
      _ = a * (u 0 * hHat w₁) + b * (v 0 * hHat w₂) := hzp
  have hterm2_le : (z 0 / m₀) * Real.log (z 0) ≤
      a * ((u 0 / m₀) * Real.log (u 0)) + b * ((v 0 / m₀) * Real.log (v 0)) := by
    have hm := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hm₀.le)
    have h1 : m₀⁻¹ * (z 0 * Real.log (z 0)) = (z 0 / m₀) * Real.log (z 0) := by ring
    have h2 : m₀⁻¹ * (a * (u 0 * Real.log (u 0)) + b * (v 0 * Real.log (v 0))) =
        a * ((u 0 / m₀) * Real.log (u 0)) + b * ((v 0 / m₀) * Real.log (v 0)) := by ring
    linarith
  by_cases h0 : u 0 = v 0
  · have hwne : w₁ ≠ w₂ := fun heq ↦ hne <| by
      have hfr : frunc u = frunc v := by
        have h1 : u 0 • w₁ = frunc u := by
          simp [w₁, frunc_normalizeVec, smul_smul, mul_inv_cancel₀ hu.ne']
        have h2 : v 0 • w₂ = frunc v := by
          simp [w₂, frunc_normalizeVec, smul_smul, mul_inv_cancel₀ hv.ne']
        rw [← h1, ← h2, h0, heq]
      rw [← consVec_head_frunc u, ← consVec_head_frunc v, h0, hfr]
    have hh_lt : hHat (frunc (normalizeVec z)) < p * hHat w₁ + q * hHat w₂ := by
      rw [hwz]
      simpa [smul_eq_mul] using hh.2 (mem_univ w₁) (mem_univ w₂) hwne hp hq hpq
    have hterm1_lt : z 0 * hHat (frunc (normalizeVec z)) <
        a * (u 0 * hHat w₁) + b * (v 0 * hHat w₂) := by
      calc z 0 * hHat (frunc (normalizeVec z))
          < z 0 * (p * hHat w₁ + q * hHat w₂) := mul_lt_mul_of_pos_left hh_lt hz
        _ = a * (u 0 * hHat w₁) + b * (v 0 * hHat w₂) := hzp
    linarith
  · have hlog_lt : z 0 * Real.log (z 0) <
        a * (u 0 * Real.log (u 0)) + b * (v 0 * Real.log (v 0)) := by
      have hsc := Real.strictConvexOn_mul_log.2 (le_of_lt hu) (le_of_lt hv) h0 ha hb hab
      simpa [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hsc
    have hterm2_lt : (z 0 / m₀) * Real.log (z 0) <
        a * ((u 0 / m₀) * Real.log (u 0)) + b * ((v 0 / m₀) * Real.log (v 0)) := by
      have hm := mul_lt_mul_of_pos_left hlog_lt (inv_pos.mpr hm₀)
      have h1 : m₀⁻¹ * (z 0 * Real.log (z 0)) = (z 0 / m₀) * Real.log (z 0) := by ring
      have h2 : m₀⁻¹ * (a * (u 0 * Real.log (u 0)) + b * (v 0 * Real.log (v 0))) =
          a * ((u 0 / m₀) * Real.log (u 0)) + b * ((v 0 / m₀) * Real.log (v 0)) := by ring
      linarith
    linarith

/-- Exact gradient of the perspective extension `perspectiveEntropy m₀ hHat` at `u` (`u₀ > 0`). -/
theorem hasGradientAt_perspectiveEntropy (m₀ : ℝ)
    {hHat : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin (n + 1))}
    {gHat : EuclideanSpace ℝ (Fin n)} (hu : 0 < u 0)
    (hh : HasGradientAt hHat gHat (frunc (normalizeVec u))) :
    HasGradientAt (perspectiveEntropy m₀ hHat)
      (consVec (hHat (frunc (normalizeVec u)) - ⟪frunc (normalizeVec u), gHat⟫ +
        (Real.log (u 0) + 1) / m₀) gHat) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfun : perspectiveEntropy m₀ hHat =
      (fun x ↦ x 0 * hHat (frunc (normalizeVec x))) +
        fun x ↦ (x 0 / m₀) * Real.log (x 0) := by
    ext x; rfl
  rw [hfun]
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x 0)
      (headCoordCLM (n := n)) u := (headCoordCLM (n := n)).hasFDerivAt
  have hψ := hasFDerivAt_frunc_normalizeVec hu.ne'
  have hh_comp := hh.hasFDerivAt.comp u hψ
  have hterm1 := h0.mul hh_comp
  have hmul_log : HasDerivAt (fun t : ℝ ↦ (t / m₀) * Real.log t)
      ((Real.log (u 0) + 1) / m₀) (u 0) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log (u 0) + 1) (u 0) :=
      ((hasDerivAt_id (u 0)).mul (Real.hasDerivAt_log hu.ne')).congr_deriv (by
        simp [mul_inv_cancel₀ hu.ne'])
    have h2 := h1.const_mul m₀⁻¹
    convert h2 using 1
    · ext t; ring
    · ring
  have hterm2 := hmul_log.comp_hasFDerivAt u h0
  have hsum : HasFDerivAt
      ((fun x ↦ x 0 * hHat (frunc (normalizeVec x))) +
        fun x ↦ (x 0 / m₀) * Real.log (x 0)) _ u :=
    hterm1.add hterm2
  refine hsum.congr_fderiv ?_
  ext d
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.smulRight_apply, headCoordCLM_apply, fruncCLM_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, inner_smul_right, inner_sub_right,
    Function.comp_apply]
  rw [inner_eq_head_add_frunc, consVec_zero, frunc_consVec,
    real_inner_comm gHat (frunc (normalizeVec u))]
  field_simp [hu.ne']
  ring

/-- Explicit `(n + 1) × (n + 1)` Hessian matrix of `perspectiveEntropy m₀ hHat` at `u` given the
reduced Hessian `Hhat` at `frunc (normalizeVec u)`. -/
noncomputable def perspectiveHessian (m₀ : ℝ) (u : EuclideanSpace ℝ (Fin (n + 1)))
    (Hhat : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  let w : Fin n → ℝ := (frunc (normalizeVec u)).ofLp
  let Hw : Fin n → ℝ := Hhat *ᵥ w
  Matrix.of fun i j ↦
    Fin.cases
      (Fin.cases ((m₀ * u 0)⁻¹ + (u 0)⁻¹ * (w ⬝ᵥ Hw)) (fun j' ↦ -(u 0)⁻¹ * Hw j') j)
      (fun i' ↦ Fin.cases (-(u 0)⁻¹ * Hw i') (fun j' ↦ (u 0)⁻¹ * Hhat i' j') j)
      i

/-- `perspectiveHessian m₀ u Hhat` is symmetric whenever `Hhat` is symmetric. -/
theorem perspectiveHessian_isHermitian (m₀ : ℝ) (u : EuclideanSpace ℝ (Fin (n + 1)))
    {Hhat : Matrix (Fin n) (Fin n) ℝ} (hHhat : Hhat.IsHermitian) :
    (perspectiveHessian m₀ u Hhat).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, perspectiveHessian, Matrix.of_apply]
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · rfl
  · rfl
  · rfl
  · simp only [Fin.cases_succ]
    have hij : Hhat j' i' = Hhat i' j' := by
      have h := congrFun (congrFun hHhat i') j'
      simpa [Matrix.conjTranspose_apply] using h
    rw [hij]

/-- Matrix-vector action of `perspectiveHessian m₀ u Hhat` on `d ∈ ℝⁿ⁺¹`. -/
theorem perspectiveHessian_mulVec (m₀ : ℝ) (u : EuclideanSpace ℝ (Fin (n + 1)))
    {Hhat : Matrix (Fin n) (Fin n) ℝ} (hHhat : Hhat.IsHermitian)
    (d : EuclideanSpace ℝ (Fin (n + 1))) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (perspectiveHessian m₀ u Hhat) d =
      consVec
        ((m₀ * u 0)⁻¹ * d 0 -
          (u 0)⁻¹ * ⟪frunc (normalizeVec u),
            Matrix.toEuclideanCLM (𝕜 := ℝ) Hhat (frunc d - d 0 • frunc (normalizeVec u))⟫)
        ((u 0)⁻¹ •
          Matrix.toEuclideanCLM (𝕜 := ℝ) Hhat (frunc d - d 0 • frunc (normalizeVec u))) := by
  set w : Fin n → ℝ := (frunc (normalizeVec u)).ofLp
  set b : Fin n → ℝ := (frunc d).ofLp
  have hsymm : w ⬝ᵥ Hhat *ᵥ b = b ⬝ᵥ Hhat *ᵥ w := by
    have hT : Hhatᵀ = Hhat := (Matrix.isHermitian_iff_isSymm.mp hHhat).eq
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hT]
  ext i
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · rw [consVec_zero]
    change (perspectiveHessian m₀ u Hhat *ᵥ d.ofLp) 0 = _
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [perspectiveHessian, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
    have hsum : ∑ j : Fin n, -(u 0)⁻¹ * (Hhat *ᵥ w) j * d j.succ =
        -(u 0)⁻¹ * (b ⬝ᵥ (Hhat *ᵥ w)) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by
        change -(u 0)⁻¹ * (Hhat *ᵥ w) j * b j = -(u 0)⁻¹ * (b j * (Hhat *ᵥ w) j); ring
    rw [hsum, Matrix.inner_toEuclideanCLM]
    change ((m₀ * u 0)⁻¹ + (u 0)⁻¹ * (w ⬝ᵥ Hhat *ᵥ w)) * d 0 + -(u 0)⁻¹ * (b ⬝ᵥ Hhat *ᵥ w) =
      (m₀ * u 0)⁻¹ * d 0 - (u 0)⁻¹ * (w ⬝ᵥ Hhat *ᵥ (b - d 0 • w))
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      hsymm]
    ring
  · rw [consVec_succ]
    change (perspectiveHessian m₀ u Hhat *ᵥ d.ofLp) i'.succ =
      (u 0)⁻¹ * (Hhat *ᵥ (b - d 0 • w)) i'
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [perspectiveHessian, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
    have hsum : ∑ j : Fin n, (u 0)⁻¹ * Hhat i' j * d j.succ =
        (u 0)⁻¹ * (Hhat *ᵥ b) i' := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by
        change (u 0)⁻¹ * Hhat i' j * b j = (u 0)⁻¹ * (Hhat i' j * b j); ring
    rw [hsum, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Quadratic form of `perspectiveHessian m₀ u Hhat`. -/
theorem perspectiveHessian_dotProduct_mulVec (m₀ : ℝ) (u : EuclideanSpace ℝ (Fin (n + 1)))
    {Hhat : Matrix (Fin n) (Fin n) ℝ} (hHhat : Hhat.IsHermitian)
    (d : Fin (n + 1) → ℝ) :
    d ⬝ᵥ (perspectiveHessian m₀ u Hhat) *ᵥ d =
      (d 0) ^ 2 / (m₀ * u 0) +
        (u 0)⁻¹ * (((fun i ↦ d i.succ) - d 0 • (frunc (normalizeVec u)).ofLp) ⬝ᵥ
          Hhat *ᵥ ((fun i ↦ d i.succ) - d 0 • (frunc (normalizeVec u)).ofLp)) := by
  let dE : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 d
  have hq : d ⬝ᵥ (perspectiveHessian m₀ u Hhat) *ᵥ d =
      ⟪dE, Matrix.toEuclideanCLM (𝕜 := ℝ) (perspectiveHessian m₀ u Hhat) dE⟫ := by
    rw [Matrix.inner_toEuclideanCLM]
  rw [hq, perspectiveHessian_mulVec m₀ u hHhat dE, inner_eq_head_add_frunc, consVec_zero,
    frunc_consVec, inner_smul_right, Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM]
  set w : Fin n → ℝ := (frunc (normalizeVec u)).ofLp
  set b : Fin n → ℝ := fun i ↦ d i.succ
  have h1 : dE 0 = d 0 := rfl
  have h2 : (frunc dE).ofLp = b := rfl
  have h3 : (frunc dE - d 0 • frunc (normalizeVec u)).ofLp = b - d 0 • w := rfl
  rw [h1, h2, h3]
  have hdot : (b - d 0 • w) ⬝ᵥ Hhat *ᵥ (b - d 0 • w) =
      b ⬝ᵥ Hhat *ᵥ (b - d 0 • w) - d 0 * (w ⬝ᵥ Hhat *ᵥ (b - d 0 • w)) := by
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [hdot, div_eq_mul_inv]
  ring

/-- `perspectiveHessian m₀ u Hhat` is positive definite whenever `m₀ > 0`, `u₀ > 0`, and `Hhat` is
positive definite. -/
theorem perspectiveHessian_posDef {m₀ : ℝ} (hm₀ : 0 < m₀)
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0)
    {Hhat : Matrix (Fin n) (Fin n) ℝ} (hHhat : Hhat.PosDef) :
    (perspectiveHessian m₀ u Hhat).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨perspectiveHessian_isHermitian m₀ u hHhat.isHermitian, fun d hd ↦ ?_⟩
  simp only [star_trivial]
  rw [perspectiveHessian_dotProduct_mulVec m₀ u hHhat.isHermitian d]
  set b : Fin n → ℝ := fun i ↦ d i.succ
  set v : Fin n → ℝ := b - d 0 • (frunc (normalizeVec u)).ofLp
  have h2_nn : 0 ≤ (u 0)⁻¹ * (v ⬝ᵥ Hhat *ᵥ v) := by
    have hv := hHhat.posSemidef.dotProduct_mulVec_nonneg v
    simp only [star_trivial] at hv
    exact mul_nonneg (inv_nonneg.mpr hu.le) hv
  by_cases hd0 : d 0 = 0
  · have hb_ne : b ≠ 0 := fun hb ↦ hd <| by
      ext i
      refine Fin.cases hd0 (fun j ↦ ?_) i
      exact congrFun hb j
    have hv_ne : v ≠ 0 := by simpa [v, hd0] using hb_ne
    have hv_pos := hHhat.dotProduct_mulVec_pos hv_ne
    simp only [star_trivial] at hv_pos
    have h1_nn : 0 ≤ (d 0) ^ 2 / (m₀ * u 0) := by positivity
    linarith [mul_pos (inv_pos.mpr hu) hv_pos]
  · have h1_pos : 0 < (d 0) ^ 2 / (m₀ * u 0) :=
      div_pos (sq_pos_of_ne_zero hd0) (mul_pos hm₀ hu)
    linarith

/-- Second derivative (Hessian) of `perspectiveEntropy m₀ hHat` at `u` (`u₀ > 0`). -/
theorem hasFDerivAt_gradient_perspectiveEntropy (m₀ : ℝ)
    {hHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {gHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin (n + 1))}
    {Hhat : Matrix (Fin n) (Fin n) ℝ} (hu : 0 < u 0)
    (hh : ∀ᶠ y in 𝓝 (frunc (normalizeVec u)), HasGradientAt hHat (gHat y) y)
    (hg : HasFDerivAt gHat (Matrix.toEuclideanCLM (𝕜 := ℝ) Hhat) (frunc (normalizeVec u)))
    (hHhat : Hhat.IsHermitian) :
    HasFDerivAt (gradient (perspectiveEntropy m₀ hHat))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (perspectiveHessian m₀ u Hhat)) u := by
  set w := frunc (normalizeVec u)
  let ψ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ frunc (normalizeVec x)
  let Lψ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (u 0)⁻¹ • (fruncCLM (n := n) - (headCoordCLM (n := n)).smulRight w)
  have hψ : HasFDerivAt ψ Lψ u := hasFDerivAt_frunc_normalizeVec hu.ne'
  let G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun x ↦ consVec (hHat (ψ x) - ⟪ψ x, gHat (ψ x)⟫ + (Real.log (x 0) + 1) / m₀) (gHat (ψ x))
  have hG_eq : gradient (perspectiveEntropy m₀ hHat) =ᶠ[𝓝 u] G := by
    have hpos : ∀ᶠ x : EuclideanSpace ℝ (Fin (n + 1)) in 𝓝 u, 0 < x 0 :=
      (headCoordCLM (n := n)).continuous.continuousAt.eventually (Ioi_mem_nhds hu)
    have hhh : ∀ᶠ x : EuclideanSpace ℝ (Fin (n + 1)) in 𝓝 u,
        HasGradientAt hHat (gHat (ψ x)) (ψ x) :=
      hψ.continuousAt.eventually hh
    filter_upwards [hpos, hhh] with x hx hgx
    exact (hasGradientAt_perspectiveEntropy m₀ hx hgx).gradient
  have htail : HasFDerivAt (fun x ↦ gHat (ψ x))
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) Hhat).comp Lψ) u := hg.comp u hψ
  have hh_at : HasGradientAt hHat (gHat w) w := hh.self_of_nhds
  have hhead1 := hh_at.hasFDerivAt.comp u hψ
  have hhead2 := hψ.inner ℝ htail
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x 0)
      (headCoordCLM (n := n)) u := (headCoordCLM (n := n)).hasFDerivAt
  have hlog : HasDerivAt (fun t : ℝ ↦ (Real.log t + 1) / m₀) ((m₀ * u 0)⁻¹) (u 0) := by
    have h1 := ((Real.hasDerivAt_log hu.ne').add_const 1).div_const m₀
    convert h1 using 1
    rw [div_eq_mul_inv, mul_comm, mul_inv]
  have hhead3 := hlog.comp_hasFDerivAt u h0
  have hhead := (hhead1.sub hhead2).add hhead3
  have hG : HasFDerivAt G _ u := (consVecCLM (n := n)).hasFDerivAt.comp u (hhead.prodMk htail)
  refine (hG.congr_of_eventuallyEq hG_eq).congr_fderiv ?_
  ext d i
  rw [perspectiveHessian_mulVec m₀ u hHhat d]
  have hLψd : Lψ d = (u 0)⁻¹ • (frunc d - d 0 • w) := by
    ext j; simp [Lψ, smul_eq_mul]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      add_apply, sub_apply, smul_apply, fderivInnerCLM_apply,
      InnerProductSpace.toDual_apply_apply, headCoordCLM_apply,
      consVecCLM_apply, consVec_zero, smul_eq_mul, hLψd, map_smul, inner_smul_right,
      inner_smul_left, RCLike.conj_to_real]
    dsimp only [ψ, w]
    rw [real_inner_comm (frunc d - d 0 • frunc (normalizeVec u)) (gHat (frunc (normalizeVec u)))]
    ring
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      consVecCLM_apply, consVec_succ, hLψd, map_smul]
    rfl

end PerspectiveExtension

/-! ### Gradient, Hessian, and Strict Convexity of `partRegEntropy` -/

section PartRegEntropyProperties

/-- Exact gradient vector `g_u^γ = α_u^γ - (γ / 2) [‖(α_u^γ)_#‖², 0ᵀ]ᵀ` of the partially
regularized entropy `partRegEntropy`. -/
noncomputable def entropyGrad (μ : Measure V)
    (m : V → EuclideanSpace ℝ (Fin (n + 1))) (γ : ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  dualMin μ m γ u - (γ / 2) • consVec (‖frunc (dualMin μ m γ u)‖ ^ 2) 0

theorem entropyGrad_def (μ : Measure V)
    (m : V → EuclideanSpace ℝ (Fin (n + 1))) (γ : ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) :
    entropyGrad μ m γ u =
      dualMin μ m γ u - (γ / 2) • consVec (‖frunc (dualMin μ m γ u)‖ ^ 2) 0 := rfl

/-- Exact gradient of the partially regularized entropy `partRegEntropy` at `u` (`u₀ > 0`,
`γ > 0`). -/
theorem hasGradientAt_partRegEntropy {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0) :
    HasGradientAt (partRegEntropy μ m γ)
      (dualMin μ m γ u - (γ / 2) • consVec (‖frunc (dualMin μ m γ u)‖ ^ 2) 0) u := by
  have heq : partRegEntropy μ m γ =ᶠ[𝓝 u]
      perspectiveEntropy m₀ (reducedEntropy μ m m₀ γ) := by
    have hpos : ∀ᶠ x : EuclideanSpace ℝ (Fin (n + 1)) in 𝓝 u, 0 < x 0 :=
      (headCoordCLM (n := n)).continuous.continuousAt.eventually (Ioi_mem_nhds hu)
    filter_upwards [hpos] with x hx
    exact partRegEntropy_eq_rescale (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hx
  have hgp := hasGradientAt_perspectiveEntropy m₀ hu
    (hasGradientAt_reducedEntropy (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ (frunc (normalizeVec u)))
  have hvec : consVec
        (reducedEntropy μ m m₀ γ (frunc (normalizeVec u)) -
          ⟪frunc (normalizeVec u), reducedDualMin μ m m₀ γ (frunc (normalizeVec u))⟫ +
          (Real.log (u 0) + 1) / m₀)
        (reducedDualMin μ m m₀ γ (frunc (normalizeVec u))) =
      dualMin μ m γ u - (γ / 2) • consVec (‖frunc (dualMin μ m γ u)‖ ^ 2) 0 := by
    set w := frunc (normalizeVec u)
    set β := reducedDualMin μ m m₀ γ w
    have hfr := frunc_dualMin_eq_reducedDualMin (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu
    have h0 := dualMin_zero_eq_theta_add (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [consVec_zero, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h0, hfr]
      rw [reducedEntropy_def,
        reducedDualObj_eq (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq γ w β, thetaMap_def,
        real_inner_comm w β]
      ring
    · simp only [consVec_succ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        mul_zero, sub_zero]
      exact (congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) hfr).symm
  rw [← hvec]
  rw [hasGradientAt_iff_hasFDerivAt] at hgp ⊢
  exact hgp.congr_of_eventuallyEq heq

/-- The Mathlib `gradient` of `partRegEntropy` equals `entropyGrad` when `u₀ > 0` and `γ > 0`. -/
theorem entropyGrad_eq_gradient {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0) :
    gradient (partRegEntropy μ m γ) u = entropyGrad μ m γ u :=
  (hasGradientAt_partRegEntropy (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu).gradient

/-- Explicit `(n + 1) × (n + 1)` Hessian matrix `K(u) = ∇² h^γ(u)` of the partially regularized
entropy `partRegEntropy`. -/
noncomputable def entropyHessian (μ : Measure V)
    (m : V → EuclideanSpace ℝ (Fin (n + 1))) (m₀ γ : ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  perspectiveHessian m₀ u
    (reducedHessian μ m m₀ γ (reducedDualMin μ m m₀ γ (frunc (normalizeVec u))))⁻¹

theorem entropyHessian_def (μ : Measure V)
    (m : V → EuclideanSpace ℝ (Fin (n + 1))) (m₀ γ : ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) :
    entropyHessian μ m m₀ γ u =
      perspectiveHessian m₀ u
        (reducedHessian μ m m₀ γ (reducedDualMin μ m m₀ γ (frunc (normalizeVec u))))⁻¹ := rfl

/-- Positive definiteness of the Hessian `entropyHessian` of `partRegEntropy` for `u₀ > 0` and
`γ > 0`. -/
theorem entropyHessian_posDef {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) {γ : ℝ} (hγ : 0 < γ)
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0) :
    (entropyHessian μ m m₀ γ u).PosDef :=
  perspectiveHessian_posDef hm₀ hu
    (reducedHessian_posDef (μ := μ) hm_meas hm_bdd hm₀ hγ _).inv

/-- Fréchet derivative of `entropyGrad` equals `Matrix.toEuclideanCLM (entropyHessian ...)` when
`u₀ > 0` and `γ > 0`. -/
theorem hasFDerivAt_entropyGrad {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0) :
    HasFDerivAt (entropyGrad μ m γ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (entropyHessian μ m m₀ γ u)) u := by
  have hfd := hasFDerivAt_gradient_perspectiveEntropy m₀ hu
    (Eventually.of_forall fun y ↦
      hasGradientAt_reducedEntropy (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ y)
    (hasFDerivAt_reducedDualMin (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ (frunc (normalizeVec u)))
    (reducedHessian_posDef (μ := μ) hm_meas hm_bdd hm₀ hγ _).inv.isHermitian
  have heq : entropyGrad μ m γ =ᶠ[𝓝 u]
      gradient (perspectiveEntropy m₀ (reducedEntropy μ m m₀ γ)) := by
    have hpos : ∀ᶠ x : EuclideanSpace ℝ (Fin (n + 1)) in 𝓝 u, 0 < x 0 :=
      (headCoordCLM (n := n)).continuous.continuousAt.eventually (Ioi_mem_nhds hu)
    filter_upwards [hpos] with x hx
    have hfg : partRegEntropy μ m γ =ᶠ[𝓝 x]
        perspectiveEntropy m₀ (reducedEntropy μ m m₀ γ) := by
      have hpos' : ∀ᶠ y : EuclideanSpace ℝ (Fin (n + 1)) in 𝓝 x, 0 < y 0 :=
        (headCoordCLM (n := n)).continuous.continuousAt.eventually (Ioi_mem_nhds hx)
      filter_upwards [hpos'] with y hy
      exact partRegEntropy_eq_rescale (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hy
    rw [← entropyGrad_eq_gradient (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hx]
    exact hfg.gradient_eq
  exact hfd.congr_of_eventuallyEq heq

/-- Strict convexity of `partRegEntropy` on the positive half-space `{u : u₀ > 0}` for `γ > 0`. -/
theorem strictConvexOn_partRegEntropy {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) :
    StrictConvexOn ℝ {u : EuclideanSpace ℝ (Fin (n + 1)) | 0 < u 0} (partRegEntropy μ m γ) := by
  have hsc := strictConvexOn_perspectiveEntropy hm₀
    (strictConvexOn_reducedEntropy (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ)
  refine ⟨hsc.1, fun u hu v hv hne a b ha hb hab ↦ ?_⟩
  have hz : a • u + b • v ∈ {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < x 0} :=
    hsc.1 hu hv ha.le hb.le hab
  rw [partRegEntropy_eq_rescale (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu,
    partRegEntropy_eq_rescale (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hv,
    partRegEntropy_eq_rescale (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hz]
  exact hsc.2 hu hv hne ha hb hab

end PartRegEntropyProperties

end Papers.arxiv_2404_14312
