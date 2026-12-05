module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, "Local ultrametric
   approximation of graph distance based Laplacian diffusion", arXiv:2412.20591,
   https://arxiv.org/abs/2412.20591. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Papers.arxiv_2412_20591.EigenpairErrorBounds
public import Papers.arxiv_2412_20591.MatrixPerturbation
public import Papers.arxiv_2412_20591.SubdominantUltrametric
public import Papers.arxiv_2412_20591.VietorisRipsPartition

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Laplacian Heat Equation Error Estimates and Theorem 3.9 Exponential-Decay Bounds

This module formalizes Subsection 3.2 Part 2 (`locUltraGraphs.tex`, lines 950–965 and 1081–1254)
of Patrick Erik Bradley, *Local ultrametric approximation of graph distance based Laplacian
diffusion* (`arXiv:2412.20591`), under standard Lean axioms.

## Main declarations (in `namespace Papers.arxiv_2412_20591`)

* `cauchySolution`, `cauchySolution_zero`, `hasDerivAt_cauchySolution`,
  `cauchySolution_of_mulVec_eq`, `norm_cauchySolution_le_of_posSemidef`: matrix-exponential
  solutions `u(t) = exp(-t M) u₀` to `\label{CP}`, and `\label{CP_A}`.
* `quotientUltrametricLaplacian`, `quotientParisiLaplacian`, `quotientPerturbationMatrix`,
  `quotientLinearPencil`, `psiErrorFactor`: quotient Laplacians `\overline{L}_ε`, `\overline{H}_ε`,
  perturbation `\overline{B}_ε`, linear pencil `\overline{A}_ε(τ)`, and factor `\Psi(•, ε)`.
* `bamiehV_and_bamiehLambda_col_zero_of_mulVec_zero`, `bamiehEigenvalue_eq_of_mulVec_zero`,
  `bamiehUnitEigenvector_eq_of_mulVec_zero`, `norm_cauchySolution_le_exp_of_orth_ker`: zero-mode
  invariance of Bamieh's series and exponential contraction of `exp(-t M₀)` on `(ker M₀)ᗮ`.
* `theorem39_exponential_decay_bound`, `tendsto_norm_cauchySolution_sub_zero`,
  `kernelLaplacian_mulVec_const_one`, `theorem39_quotient_exponential_decay_bound`,
  `theorem39_graph_exponential_decay_bound`, `theorem39_nonvacuity_witness`: exact Theorem 3.9
  exponential-decay bounds (`C_γ = 4`, `C_w = 24 / d_min`), decay to `0` as `t → ∞`, quotient and
  graph Laplacian instantiations, and a `Fin 2` non-vacuity witness.
* `unitary_l1_norm_counterexample`: counterexample to the intermediate `ℓ¹`-norm inequality
  `‖a_A - O a_A‖_1 ≤ 2 ‖a_A‖_1` in the paper's proof of Theorem 3.9.
* `abs_exp_neg_sub_exp_neg_le`, `norm_cauchySolution_sub_le_eigenpair`,
  `cauchySolution_sub_norm_le_psi`, `norm_cauchySolution_sub_le_duhamel`: sharp exponentially
  decaying modal and unconditional Duhamel heat-equation error bounds.

## Source correspondence

* Cauchy problems (`\label{CP}`, lines 951–963, 1081–1122) —
  `cauchySolution*`, `quotientUltrametricLaplacian`, `quotientParisiLaplacian`,
  `quotientPerturbationMatrix`, `quotientLinearPencil`, `psiErrorFactor`
* Theorem 3.9 (lines 1124–1253) — `theorem39_exponential_decay_bound`,
  `tendsto_norm_cauchySolution_sub_zero`, `theorem39_quotient_exponential_decay_bound`,
  `theorem39_graph_exponential_decay_bound`, `theorem39_nonvacuity_witness`,
  `unitary_l1_norm_counterexample`, `cauchySolution_sub_norm_le_psi`,
  `norm_cauchySolution_sub_le_eigenpair`, `norm_cauchySolution_sub_le_duhamel`

## Formalization notes

In the paper's proof of Theorem 3.9 (line 1217), the intermediate step
`‖a_A - O a_A‖_1 ≤ ‖1 - O‖ ‖a_A‖_1 ≤ 2 ‖a_A‖_1` conflates the `ℓ²`-operator norm bound
`‖I - O‖_2 ≤ 2` for a unitary matrix `O` with the `ℓ¹`-induced matrix norm
(`unitary_l1_norm_counterexample` exhibits the `4 × 4` orthogonal Walsh–Hadamard matrix `O` and
`a = ![1, 0, 0, 0]` with `‖a - (-O) *ᵥ a‖_1 = 3 > 2`). Theorem 3.9 itself nevertheless holds
verbatim on connected graph Laplacians with the Theorem 2.7 constants `C_γ = 4` and
`C_w = 24 / d_min`: since `‖A₁‖ < d_min / 6` implies `Ψ_γ < d_min / 3 < (2 / 3) d_min < λ_j(1)`
and `Ψ_γ < d_min ≤ λ_{0, j}` for every nonzero mode `j ≠ j₀` while the zero mode `j₀` cancels,
`theorem39_exponential_decay_bound` proves the exact exponential-decay bound directly without an
`ℓ¹` unitary-change estimate.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius Topology RealInnerProductSpace

namespace Papers.arxiv_2412_20591

/-! ### Matrix-exponential Cauchy problems and quotient operators -/

/-- Solution `u(t) = exp(-t M) u₀` to the linear heat Cauchy problem `∂_t u + M u = 0`,
`u(0) = u₀`. -/
@[expose] noncomputable def cauchySolution {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (u₀ : EuclideanSpace ℝ n) (t : ℝ) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 ((NormedSpace.exp ((-t) • M)) *ᵥ u₀.ofLp)

/-- Unfolding identity for `cauchySolution`. -/
theorem cauchySolution_def {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (u₀ : EuclideanSpace ℝ n) (t : ℝ) :
    cauchySolution M u₀ t = WithLp.toLp 2 ((NormedSpace.exp ((-t) • M)) *ᵥ u₀.ofLp) := rfl

/-- Initial-value identity `cauchySolution M u₀ 0 = u₀`. -/
@[simp, grind =]
theorem cauchySolution_zero {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (u₀ : EuclideanSpace ℝ n) : cauchySolution M u₀ 0 = u₀ := by
  ext i; simp [cauchySolution, NormedSpace.exp_zero]

/-- Linearity of `cauchySolution M · t` under scalar multiplication. -/
theorem cauchySolution_smul {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (c : ℝ) (u₀ : EuclideanSpace ℝ n) (t : ℝ) :
    cauchySolution M (c • u₀) t = c • cauchySolution M u₀ t := by
  ext i; simp [cauchySolution, Matrix.mulVec_smul]

/-- Linearity of `cauchySolution M · t` under finite sums. -/
theorem cauchySolution_sum {n ι : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (s : Finset ι) (f : ι → EuclideanSpace ℝ n) (t : ℝ) :
    cauchySolution M (∑ j ∈ s, f j) t = ∑ j ∈ s, cauchySolution M (f j) t := by
  ext i; simp [cauchySolution, Matrix.mulVec_sum, Finset.sum_apply]

private lemma norm_toLp_mulVec_le_frobenius_norm {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (w : EuclideanSpace ℝ n) :
    ‖WithLp.toLp 2 (A *ᵥ w.ofLp)‖ ≤ ‖A‖ * ‖w‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, ← real_inner_self_eq_norm_sq A,
    Matrix.frobenius_real_inner_eq_sum_mul, EuclideanSpace.norm_sq_eq]
  have hcs : ∀ i : n, ‖(A *ᵥ w.ofLp) i‖ ^ 2 ≤ (∑ j : n, A i j ^ 2) * ∑ j : n, ‖w.ofLp j‖ ^ 2 :=
    fun i ↦ by
      rw [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
      simpa [Real.norm_eq_abs, sq_abs] using
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n) (fun j ↦ A i j) (fun j ↦ w.ofLp j)
  calc ∑ i : n, ‖(A *ᵥ w.ofLp) i‖ ^ 2
      ≤ ∑ i : n, (∑ j : n, A i j ^ 2) * ∑ j : n, ‖w.ofLp j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hcs i
    _ = (∑ i : n, ∑ j : n, A i j * A i j) * ∑ j : n, ‖w.ofLp j‖ ^ 2 := by
        rw [← Finset.sum_mul]
        exact congrArg (· * _) (Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ by ring)

private lemma isBoundedLinearMap_toLp_mulVec {n : Type*} [Fintype n] (v : n → ℝ) :
    IsBoundedLinearMap ℝ (fun A : Matrix n n ℝ ↦ WithLp.toLp 2 (A *ᵥ v)) where
  map_add A B := by ext i; simp [Matrix.add_mulVec]
  map_smul c A := by ext i; simp [Matrix.smul_mulVec]
  bound := ⟨‖WithLp.toLp 2 v‖ + 1, by positivity, fun A ↦
    (norm_toLp_mulVec_le_frobenius_norm A (WithLp.toLp 2 v)).trans
      (by nlinarith [norm_nonneg A])⟩

/-- Time derivative `(d/dt) cauchySolution M u₀ t = -M cauchySolution M u₀ t` of the heat
Cauchy problem. -/
theorem hasDerivAt_cauchySolution {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (u₀ : EuclideanSpace ℝ n) (t : ℝ) :
    HasDerivAt (fun s ↦ cauchySolution M u₀ s)
      (WithLp.toLp 2 (-(M *ᵥ (cauchySolution M u₀ t).ofLp))) t := by
  have hexp := (hasDerivAt_exp_smul_const' M (-t)).scomp t (hasDerivAt_neg t)
  refine ((isBoundedLinearMap_toLp_mulVec u₀.ofLp).hasFDerivAt.comp_hasDerivAt t hexp).congr_deriv
    ?_
  ext i
  change (((-1 : ℝ) • (M * NormedSpace.exp ((-t) • M))) *ᵥ u₀.ofLp) i =
    (-(M *ᵥ (cauchySolution M u₀ t).ofLp)) i
  simp [cauchySolution, Matrix.neg_mulVec, Matrix.mulVec_mulVec]

private lemma matrix_pow_mulVec_of_mulVec_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {v : n → ℝ} {c : ℝ} (hv : A *ᵥ v = c • v) (k : ℕ) :
    (A ^ k) *ᵥ v = (c ^ k) • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, ← pow_succ]

/-- Exact modal evolution: if `M *ᵥ v = μ • v`, then `cauchySolution M v t = exp(-t * μ) • v`. -/
theorem cauchySolution_of_mulVec_eq {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {v : EuclideanSpace ℝ n} {μ : ℝ}
    (hv : M *ᵥ v.ofLp = μ • v.ofLp) (t : ℝ) :
    cauchySolution M v t = Real.exp (-t * μ) • v := by
  have hA : ((-t) • M) *ᵥ v.ofLp = (-t * μ) • v.ofLp := by rw [Matrix.smul_mulVec, hv, smul_smul]
  let ev : Matrix n n ℝ →L[ℝ] EuclideanSpace ℝ n :=
    (isBoundedLinearMap_toLp_mulVec v.ofLp).toContinuousLinearMap
  have hsumm : Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • ((-t) • M) ^ k) :=
    (NormedSpace.expSeries_summable ((-t) • M)).congr fun k ↦
      NormedSpace.expSeries_apply_eq ((-t) • M) k
  have hterm : ∀ k : ℕ, ev (((k.factorial : ℝ)⁻¹) • ((-t) • M) ^ k) =
      (((k.factorial : ℝ)⁻¹) * (-t * μ) ^ k) • v := fun k ↦ by
    ext i
    change ((((k.factorial : ℝ)⁻¹) • ((-t) • M) ^ k) *ᵥ v.ofLp) i =
      ((((k.factorial : ℝ)⁻¹) * (-t * μ) ^ k) • v).ofLp i
    rw [Matrix.smul_mulVec, matrix_pow_mulVec_of_mulVec_eq hA k]; simp [mul_assoc]
  have hscalar : Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) * (-t * μ) ^ k) := by
    simpa [div_eq_inv_mul] using Real.summable_pow_div_factorial (-t * μ)
  rw [cauchySolution_def]
  change ev (NormedSpace.exp ((-t) • M)) = Real.exp (-t * μ) • v
  have hmap : ev (NormedSpace.exp ((-t) • M)) =
      ∑' k : ℕ, ev (((k.factorial : ℝ)⁻¹) • ((-t) • M) ^ k) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]; exact ev.map_tsum hsumm
  rw [hmap]
  simp_rw [hterm]
  rw [hscalar.tsum_smul_const v, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  exact congrArg (· • v) (tsum_congr fun k ↦ by simp [smul_eq_mul])

/-- Contraction of the heat semigroup in Euclidean norm for any positive-semidefinite matrix `M`
and `t ≥ 0`. -/
theorem norm_cauchySolution_le_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) (w : EuclideanSpace ℝ n) {t : ℝ} (ht : 0 ≤ t) :
    ‖cauchySolution M w t‖ ≤ ‖w‖ := by
  let b := hM.isHermitian.eigenvectorBasis
  let lam := hM.isHermitian.eigenvalues
  have hlam_nonneg : ∀ i : n, 0 ≤ lam i := fun i ↦ by
    change 0 ≤ hM.isHermitian.eigenvalues i
    rw [show hM.isHermitian.eigenvalues i = dotProduct (b i).ofLp (M *ᵥ (b i).ofLp) by
      simpa [b] using hM.isHermitian.eigenvalues_eq i]
    exact hM.dotProduct_mulVec_nonneg (b i).ofLp
  have hsol : cauchySolution M w t = ∑ i : n, (b.repr w i * Real.exp (-t * lam i)) • b i := by
    conv_lhs => rw [(b.sum_repr w).symm]
    rw [cauchySolution_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cauchySolution_smul, cauchySolution_of_mulVec_eq (hM.isHermitian.mulVec_eigenvectorBasis i),
      smul_smul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hsol_repr : b.repr (cauchySolution M w t) =
      WithLp.toLp 2 fun i : n ↦ b.repr w i * Real.exp (-t * lam i) := by
    rw [hsol]; ext i; simp [b.repr_self, Pi.single_apply]
  have hnorm_sol : ‖cauchySolution M w t‖ ^ 2 = ∑ i : n, (b.repr w i * Real.exp (-t * lam i)) ^ 2 :=
    by rw [← b.repr.norm_map, hsol_repr, EuclideanSpace.norm_sq_eq]
       exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, mul_pow]
  have hnorm_w : ‖w‖ ^ 2 = ∑ i : n, (b.repr w i) ^ 2 := by
    rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]
  rw [hnorm_sol, hnorm_w]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hexp_le : Real.exp (-t * lam i) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hlam_nonneg i])
  have hexp_sq : (Real.exp (-t * lam i)) ^ 2 ≤ 1 := by nlinarith [Real.exp_pos (-t * lam i)]
  calc (b.repr w i * Real.exp (-t * lam i)) ^ 2 = (b.repr w i) ^ 2 * (Real.exp (-t * lam i)) ^ 2 :=
        by ring
    _ ≤ (b.repr w i) ^ 2 * 1 := mul_le_mul_of_nonneg_left hexp_sq (sq_nonneg _)
    _ = (b.repr w i) ^ 2 := mul_one _

/-- Quotient ultrametric Laplacian `\overline{L}_ε` on `VrCluster G w ε` induced by the
subdominant ultrametric of `quotientDist G w ε` at exponent `α`. -/
@[expose] noncomputable def quotientUltrametricLaplacian {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (ε α : ℝ) : Matrix (VrCluster G w ε) (VrCluster G w ε) ℝ := by
  classical exact ultrametricPowerLaplacian (quotientDist G w ε) α

/-- Unfolding identity for `quotientUltrametricLaplacian`. -/
theorem quotientUltrametricLaplacian_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (ε α : ℝ) :
    quotientUltrametricLaplacian G w ε α =
      by classical exact ultrametricPowerLaplacian (quotientDist G w ε) α := rfl

/-- Quotient Parisi Laplacian `\overline{H}_ε` on `VrCluster G w ε` induced by the inter-cluster
distance `quotientDist G w ε` at exponent `α`. -/
@[expose] noncomputable def quotientParisiLaplacian {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (ε α : ℝ) : Matrix (VrCluster G w ε) (VrCluster G w ε) ℝ := by
  classical exact distPowerLaplacian (quotientDist G w ε) α

/-- Unfolding identity for `quotientParisiLaplacian`. -/
theorem quotientParisiLaplacian_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (ε α : ℝ) :
    quotientParisiLaplacian G w ε α =
      by classical exact distPowerLaplacian (quotientDist G w ε) α := rfl

/-- `quotientUltrametricLaplacian G w ε α` is positive semidefinite on any finite connected
positively weighted graph. -/
theorem posSemidef_quotientUltrametricLaplacian {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (ε α : ℝ) :
    (quotientUltrametricLaplacian G w ε α).PosSemidef := by
  classical exact posSemidef_ultrametricPowerLaplacian (isFiniteMetricOn_quotientDist hconn hw ε) α

/-- `quotientParisiLaplacian G w ε α` is positive semidefinite on any finite connected
positively weighted graph. -/
theorem posSemidef_quotientParisiLaplacian {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (ε α : ℝ) :
    (quotientParisiLaplacian G w ε α).PosSemidef := by
  classical exact posSemidef_distPowerLaplacian (isFiniteMetricOn_quotientDist hconn hw ε) α

/-- Quotient perturbation matrix `\overline{B}_ε = \overline{H}_ε - \overline{L}_ε` on
`VrCluster G w ε`. -/
@[expose] noncomputable def quotientPerturbationMatrix {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (ε α : ℝ) : Matrix (VrCluster G w ε) (VrCluster G w ε) ℝ :=
  quotientParisiLaplacian G w ε α - quotientUltrametricLaplacian G w ε α

/-- Unfolding identity for `quotientPerturbationMatrix`. -/
theorem quotientPerturbationMatrix_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (ε α : ℝ) :
    quotientPerturbationMatrix G w ε α =
      quotientParisiLaplacian G w ε α - quotientUltrametricLaplacian G w ε α := rfl

/-- Quotient affine-linear pencil `\overline{A}_ε(τ) = \overline{L}_ε + τ • \overline{B}_ε` on
`VrCluster G w ε`. -/
@[expose] noncomputable def quotientLinearPencil {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (ε α τ : ℝ) : Matrix (VrCluster G w ε) (VrCluster G w ε) ℝ :=
  affineLinearPencil (quotientUltrametricLaplacian G w ε α)
    (quotientPerturbationMatrix G w ε α) τ

/-- Unfolding identity for `quotientLinearPencil`. -/
theorem quotientLinearPencil_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (ε α τ : ℝ) :
    quotientLinearPencil G w ε α τ =
      affineLinearPencil (quotientUltrametricLaplacian G w ε α)
        (quotientPerturbationMatrix G w ε α) τ := rfl

/-- At `τ = 0`, `quotientLinearPencil G w ε α 0 = quotientUltrametricLaplacian G w ε α`. -/
@[simp, grind =]
theorem quotientLinearPencil_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (ε α : ℝ) :
    quotientLinearPencil G w ε α 0 = quotientUltrametricLaplacian G w ε α := by
  simp [quotientLinearPencil]

/-- At `τ = 1`, `quotientLinearPencil G w ε α 1 = quotientParisiLaplacian G w ε α`. -/
@[simp, grind =]
theorem quotientLinearPencil_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (ε α : ℝ) :
    quotientLinearPencil G w ε α 1 = quotientParisiLaplacian G w ε α := by
  simp [quotientLinearPencil, quotientPerturbationMatrix]

/-- Rational perturbation error factor
`\Psi(•, ε) = C_• ‖B‖_F (1 + ‖B‖_F / (d_{min} / 6))^{-1}`. -/
@[expose] noncomputable def psiErrorFactor (C_bullet normB d_min : ℝ) : ℝ :=
  C_bullet * normB * (1 + normB / (d_min / 6))⁻¹

/-- Unfolding identity for `psiErrorFactor`. -/
theorem psiErrorFactor_def (C_bullet normB d_min : ℝ) :
    psiErrorFactor C_bullet normB d_min = C_bullet * normB * (1 + normB / (d_min / 6))⁻¹ := rfl

/-! ### Proof-step counterexample for the `ℓ¹` unitary-norm estimate -/

/-- Counterexample to the `ℓ¹`-norm inequality `‖a_A - O a_A‖_1 ≤ 2 ‖a_A‖_1` in the proof of
Theorem 3.9: on `Fin 4`, the `4 × 4` orthogonal Walsh–Hadamard matrix `O` satisfies
`Oᵀ * O = 1` and `(-O)ᵀ * (-O) = 1`, yet for `a = ![1, 0, 0, 0]` (`‖a‖_1 = 1`),
`‖a - (-O) *ᵥ a‖_1 = 3 > 2 = 2 ‖a‖_1`. -/
theorem unitary_l1_norm_counterexample :
    ∃ (O : Matrix (Fin 4) (Fin 4) ℝ) (a : Fin 4 → ℝ),
      Oᵀ * O = 1 ∧
      (-O)ᵀ * (-O) = 1 ∧
      (∑ i : Fin 4, |a i|) = 1 ∧
      2 * (∑ i : Fin 4, |a i|) < ∑ i : Fin 4, |(a - (-O) *ᵥ a) i| := by
  let O : Matrix (Fin 4) (Fin 4) ℝ :=
    !![ 1 / 2,  1 / 2,  1 / 2,  1 / 2;
        1 / 2, -1 / 2,  1 / 2, -1 / 2;
        1 / 2,  1 / 2, -1 / 2, -1 / 2;
        1 / 2, -1 / 2, -1 / 2,  1 / 2]
  let a : Fin 4 → ℝ := ![1, 0, 0, 0]
  have hO_orth : Oᵀ * O = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [O, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have ha_norm : (∑ i : Fin 4, |a i|) = 1 := by simp [a, Fin.sum_univ_four]
  have hdiff_norm : (∑ i : Fin 4, |(a - (-O) *ᵥ a) i|) = 3 := by
    simp only [Fin.sum_univ_four, Pi.sub_apply, Matrix.mulVec, dotProduct, O, a]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  exact ⟨O, a, hO_orth, by simpa [Matrix.transpose_neg] using hO_orth, ha_norm, by linarith⟩

/-! ### Zero-mode invariance of Bamieh's series and contraction on `(ker M₀)ᗮ` -/

private lemma eigenbasis_mulVec_col {n : Type*} [Fintype n] [DecidableEq n]
    {M₀ V₀ : Matrix n n ℝ} {lam₀ : n → ℝ}
    (hM₀ : M₀ * V₀ = V₀ * Matrix.diagonal lam₀) (j : n) :
    M₀ *ᵥ (fun i ↦ V₀ i j) = lam₀ j • (fun i ↦ V₀ i j) := by
  ext i
  have hij := congrArg (fun M : Matrix n n ℝ ↦ M i j) hM₀
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_comm] using hij

private lemma euclidean_col_norm_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {V₀ : Matrix n n ℝ} (hV₀ : V₀ᵀ * V₀ = 1) (j : n) :
    ‖WithLp.toLp 2 (fun i ↦ V₀ i j)‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, one_pow]
  have hjj : (V₀ᵀ * V₀) j j = 1 := by rw [hV₀, Matrix.one_apply_eq]
  rw [← hjj, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq]

private lemma isSymm_of_eigenbasis {n : Type*} [Fintype n] [DecidableEq n]
    {M₀ V₀ : Matrix n n ℝ} {lam₀ : n → ℝ}
    (hM₀ : M₀ * V₀ = V₀ * Matrix.diagonal lam₀) (hV₀ : V₀ᵀ * V₀ = 1) : M₀.IsSymm := by
  have hM₀_eq : M₀ = V₀ * Matrix.diagonal lam₀ * V₀ᵀ := by
    calc M₀ = M₀ * (V₀ * V₀ᵀ) := by rw [mul_eq_one_comm.mp hV₀, Matrix.mul_one]
      _ = (M₀ * V₀) * V₀ᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = V₀ * Matrix.diagonal lam₀ * V₀ᵀ := by rw [hM₀]
  rw [hM₀_eq]; ext i j; simp [Matrix.mul_apply, Matrix.diagonal, mul_comm, mul_left_comm]

/-- Zero-mode invariance of Bamieh's perturbation coefficients: if `A₁` annihilates the `j₀`-th
column of `V₀`, then column `j₀` of both `bamiehV V₀ A₁ lam₀ k` and `bamiehLambda V₀ A₁ lam₀ k`
vanishes identically for every order `k ≥ 1`. -/
theorem bamiehV_and_bamiehLambda_col_zero_of_mulVec_zero {n : Type*} [Fintype n] [DecidableEq n]
    {V₀ A₁ : Matrix n n ℝ} {lam₀ : n → ℝ} {j₀ : n}
    (hzero : A₁ *ᵥ (fun i ↦ V₀ i j₀) = 0) :
    ∀ k : ℕ, 1 ≤ k →
      (∀ i : n, bamiehV V₀ A₁ lam₀ k i j₀ = 0) ∧
      (∀ i : n, bamiehLambda V₀ A₁ lam₀ k i j₀ = 0) := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hA₁V : ∀ i : n, (A₁ * bamiehV V₀ A₁ lam₀ m) i j₀ = 0 := fun i ↦ by
      rcases m with _ | m'
      · simpa [bamiehV_zero, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hzero i
      · rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun r _ ↦ by rw [(ih m' (Nat.lt_succ_self m')).1 r, mul_zero]
    have hLam : ∀ i : n, bamiehLambda V₀ A₁ lam₀ (m + 1) i j₀ = 0 := fun i ↦ by
      rw [bamiehLambda_succ]
      by_cases hij : i = j₀
      · subst hij
        rw [diagPart_apply_diag, Matrix.mul_assoc, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun r _ ↦ by rw [hA₁V r, mul_zero]
      · exact diagPart_apply_of_ne _ hij
    have hV : ∀ i : n, bamiehV V₀ A₁ lam₀ (m + 1) i j₀ = 0 := fun i ↦ by
      rw [bamiehV_succ]
      let M := (∑ ℓ ∈ Finset.range (m + 1),
        bamiehV V₀ A₁ lam₀ ℓ * bamiehLambda V₀ A₁ lam₀ (m + 1 - ℓ)) - A₁ * bamiehV V₀ A₁ lam₀ m
      have hM : ∀ r : n, M r j₀ = 0 := fun r ↦ by
        change (∑ ℓ ∈ Finset.range (m + 1),
          bamiehV V₀ A₁ lam₀ ℓ * bamiehLambda V₀ A₁ lam₀ (m + 1 - ℓ)) r j₀ -
            (A₁ * bamiehV V₀ A₁ lam₀ m) r j₀ = 0
        rw [Matrix.sum_apply, hA₁V r, sub_zero]
        refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hℓ_lt : ℓ < m + 1 := Finset.mem_range.mp hℓ
        have hlam_s : bamiehLambda V₀ A₁ lam₀ (m + 1 - ℓ) s j₀ = 0 := by
          rcases ℓ with _ | ℓ'
          · simpa using hLam s
          · rw [show m + 1 - (ℓ' + 1) = (m - ℓ' - 1) + 1 by omega]
            exact (ih (m - ℓ' - 1) (by omega)).2 s
        rw [hlam_s, mul_zero]
      change (V₀ * (spectralGapMatrix lam₀ ⊙ (V₀ᵀ * M))) i j₀ = 0
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [Matrix.hadamard_apply, Matrix.mul_apply,
        Finset.sum_eq_zero fun s _ ↦ by rw [hM s, mul_zero], mul_zero, mul_zero]
    exact ⟨hV, hLam⟩

/-- If `A₁` annihilates column `j₀` of `V₀`, then the `j₀`-th Bamieh perturbed eigenvalue at
`t = 1` equals the unperturbed eigenvalue `lam₀ j₀`. -/
theorem bamiehEigenvalue_eq_of_mulVec_zero {n : Type*} [Fintype n] [DecidableEq n]
    {V₀ A₁ : Matrix n n ℝ} {lam₀ : n → ℝ} {j₀ : n}
    (hzero : A₁ *ᵥ (fun i ↦ V₀ i j₀) = 0) :
    bamiehEigenvalue V₀ A₁ lam₀ j₀ 1 = lam₀ j₀ := by
  rw [bamiehEigenvalue_def, tsum_eq_single 0]
  · simp [bamiehLambda_zero]
  · intro k hk
    rw [(bamiehV_and_bamiehLambda_col_zero_of_mulVec_zero (lam₀ := lam₀) hzero k
      (Nat.pos_of_ne_zero hk)).2 j₀, zero_mul]

private lemma matrix_tsum_apply_entry {n : Type*} {f : ℕ → Matrix n n ℝ}
    (hf : Summable f) (i j : n) :
    (∑' k : ℕ, f k) i j = ∑' k : ℕ, f k i j := by
  let ev : Matrix n n ℝ →+ ℝ := ⟨⟨fun M ↦ M i j, rfl⟩, fun _ _ ↦ rfl⟩
  have hcont : Continuous (fun M : Matrix n n ℝ ↦ M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact (hf.hasSum.map ev hcont).tsum_eq.symm

/-- If `V₀ᵀ * V₀ = 1`, `‖A₁‖ ≤ minSpectralGap lam₀ / 6`, and `A₁` annihilates column `j₀` of `V₀`,
then the `j₀`-th Bamieh unit perturbed eigenvector at `t = 1` equals column `j₀` of `V₀`. -/
theorem bamiehUnitEigenvector_eq_of_mulVec_zero {n : Type*} [Fintype n] [DecidableEq n]
    {V₀ A₁ : Matrix n n ℝ} {lam₀ : n → ℝ} {j₀ : n}
    (hV₀ : V₀ᵀ * V₀ = 1) (hgap : 0 < minSpectralGap lam₀)
    (hA₁ : ‖A₁‖ ≤ minSpectralGap lam₀ / 6)
    (hzero : A₁ *ᵥ (fun i ↦ V₀ i j₀) = 0) :
    bamiehUnitEigenvector V₀ A₁ lam₀ j₀ 1 = WithLp.toLp 2 (fun i ↦ V₀ i j₀) := by
  have hsum : Summable (fun k : ℕ ↦ (1 : ℝ) ^ k • bamiehV V₀ A₁ lam₀ k) :=
    (summable_norm_bamiehV_smul hV₀ hgap hA₁ (by norm_num)).of_norm
  have heig : bamiehEigenvector V₀ A₁ lam₀ j₀ 1 = WithLp.toLp 2 (fun i ↦ V₀ i j₀) := by
    ext i
    change bamiehMatrixV V₀ A₁ lam₀ 1 i j₀ = V₀ i j₀
    rw [bamiehMatrixV_def, matrix_tsum_apply_entry hsum i j₀, tsum_eq_single 0]
    · simp [bamiehV_zero]
    · intro k hk
      simp [(bamiehV_and_bamiehLambda_col_zero_of_mulVec_zero (lam₀ := lam₀) hzero k
        (Nat.pos_of_ne_zero hk)).1 i]
  rw [bamiehUnitEigenvector_def, heig, euclidean_col_norm_eq_one hV₀ j₀, inv_one, one_smul]

/-- Exponential contraction of `cauchySolution M₀ · t` on the orthogonal complement of column `j₀`
of an orthonormal eigenbasis `V₀` of `M₀`: if `lam_pos ≤ lam₀ j` for all `j ≠ j₀` and
`⟪w, col_{j₀}(V₀)⟫ = 0`, then `‖cauchySolution M₀ w t‖ ≤ exp(-lam_pos * t) * ‖w‖` for `t ≥ 0`. -/
theorem norm_cauchySolution_le_exp_of_orth_ker {n : Type*} [Fintype n] [DecidableEq n]
    {M₀ V₀ : Matrix n n ℝ} {lam₀ : n → ℝ} {j₀ : n} {lam_pos : ℝ}
    (hM₀ : M₀ * V₀ = V₀ * Matrix.diagonal lam₀) (hV₀ : V₀ᵀ * V₀ = 1)
    (hlam_pos : ∀ j : n, j ≠ j₀ → lam_pos ≤ lam₀ j)
    {w : EuclideanSpace ℝ n}
    (horth : ⟪w, WithLp.toLp 2 (fun i ↦ V₀ i j₀)⟫ = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖cauchySolution M₀ w t‖ ≤ Real.exp (-lam_pos * t) * ‖w‖ := by
  let v₀ : n → EuclideanSpace ℝ n := fun j ↦ WithLp.toLp 2 (fun i ↦ V₀ i j)
  let c : n → ℝ := fun j ↦ (V₀ᵀ *ᵥ w.ofLp) j
  have hnorm_lin : ∀ x : n → ℝ, ‖∑ j : n, x j • v₀ j‖ ^ 2 = ∑ j : n, x j ^ 2 := fun x ↦ by
    have hvec : (∑ j : n, x j • v₀ j).ofLp = V₀ *ᵥ x := by
      ext i; simp [v₀, Matrix.mulVec, dotProduct, mul_comm]
    rw [EuclideanSpace.norm_sq_eq]
    have hsq : ∑ i : n, ‖(∑ j : n, x j • v₀ j).ofLp i‖ ^ 2 = dotProduct (V₀ *ᵥ x) (V₀ *ᵥ x) := by
      rw [hvec, dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq]
    rw [hsq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hV₀,
      Matrix.one_mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hw_eq : w = ∑ j : n, c j • v₀ j := by
    ext i
    have hmul : (V₀ *ᵥ (V₀ᵀ *ᵥ w.ofLp)) i = w.ofLp i := by
      rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp hV₀, Matrix.one_mulVec]
    simpa [c, v₀, Matrix.mulVec, dotProduct, mul_comm] using hmul.symm
  have hc_zero : c j₀ = 0 := by
    simpa [PiLp.inner_apply, c, v₀, Matrix.mulVec, dotProduct] using horth
  have hsol : cauchySolution M₀ w t = ∑ j : n, (c j * Real.exp (-t * lam₀ j)) • v₀ j := by
    conv_lhs => rw [hw_eq]
    rw [cauchySolution_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cauchySolution_smul, cauchySolution_of_mulVec_eq (eigenbasis_mulVec_col hM₀ j) t, smul_smul]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [hsol, hnorm_lin, mul_pow, show ‖w‖ ^ 2 = ∑ j : n, c j ^ 2 by
    conv_lhs => rw [hw_eq]; exact hnorm_lin c, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj : j = j₀
  · subst hj; simp [hc_zero]
  · have hexp_sq : Real.exp (-t * lam₀ j) ^ 2 ≤ Real.exp (-lam_pos * t) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by nlinarith [hlam_pos j hj])) 2
    calc (c j * Real.exp (-t * lam₀ j)) ^ 2 = Real.exp (-t * lam₀ j) ^ 2 * c j ^ 2 := by ring
      _ ≤ Real.exp (-lam_pos * t) ^ 2 * c j ^ 2 :=
        mul_le_mul_of_nonneg_right hexp_sq (sq_nonneg _)

/-! ### Theorem 3.9 exponential-decay bounds and concrete graph instantiations -/

private lemma eigenvalues_nonneg_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {M₀ V₀ : Matrix n n ℝ} {lam₀ : n → ℝ}
    (hpsd : M₀.PosSemidef) (hM₀ : M₀ * V₀ = V₀ * Matrix.diagonal lam₀)
    (hV₀ : V₀ᵀ * V₀ = 1) (j : n) : 0 ≤ lam₀ j := by
  let v : n → ℝ := fun i ↦ V₀ i j
  have hv_dot : dotProduct v v = 1 := by
    have hjj : (V₀ᵀ * V₀) j j = 1 := by rw [hV₀, Matrix.one_apply_eq]
    simpa [v, Matrix.mul_apply, dotProduct] using hjj
  have hnn : 0 ≤ dotProduct v (M₀ *ᵥ v) := hpsd.dotProduct_mulVec_nonneg v
  rwa [eigenbasis_mulVec_col hM₀ j, dotProduct_smul, hv_dot, smul_eq_mul, mul_one] at hnn

private lemma psiErrorFactor_four_lt_third {d x : ℝ} (hd : 0 < d) (hx0 : 0 ≤ x) (hx : x < d / 6) :
    psiErrorFactor 4 x d < d / 3 := by
  have hden : 0 < 1 + x / (d / 6) := by positivity
  rw [psiErrorFactor_def, ← div_eq_mul_inv, div_lt_iff₀ hden]
  have hrhs : d / 3 * (1 + x / (d / 6)) = d / 3 + 2 * x := by field_simp [hd.ne']; ring
  linarith

private lemma bamiehEigenvalue_gt_two_thirds_gap {n : Type*} [Fintype n] [DecidableEq n]
    {A₀ V₀ A₁ : Matrix n n ℝ} {lam₀ : n → ℝ} {j₀ j : n}
    (hA₀ : A₀ * V₀ = V₀ * Matrix.diagonal lam₀) (hV₀ : V₀ᵀ * V₀ = 1)
    (hinj : Function.Injective lam₀) (hgap : 0 < minSpectralGap lam₀)
    (hlam₀ : ∀ k : n, 0 ≤ lam₀ k) (hlam₀_zero : lam₀ j₀ = 0)
    (hA₁ : ‖A₁‖ < minSpectralGap lam₀ / 6) (hj : j ≠ j₀) :
    2 / 3 * minSpectralGap lam₀ < bamiehEigenvalue V₀ A₁ lam₀ j 1 := by
  have hlam_ge : minSpectralGap lam₀ ≤ lam₀ j := by
    have hle := minSpectralGap_le_abs_sub (hinj.ne hj)
    rwa [hlam₀_zero, sub_zero, abs_of_nonneg (hlam₀ j)] at hle
  have herr : |bamiehEigenvalue V₀ A₁ lam₀ j 1 - lam₀ j| ≤
      psiErrorFactor 4 ‖A₁‖ (minSpectralGap lam₀) :=
    (bamieh_eigenpair_explicit_error_bound hA₀ hV₀ hinj hgap hA₁ j).2.2.2.1
  linarith [(abs_le.mp herr).1, psiErrorFactor_four_lt_third hgap (norm_nonneg A₁) hA₁]

private lemma bamiehUnitEigenvector_inner_zero_mode_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A₀ V₀ A₁ : Matrix n n ℝ} {lam₀ : n → ℝ} {j₀ j : n}
    (hA₀ : A₀ * V₀ = V₀ * Matrix.diagonal lam₀) (hV₀ : V₀ᵀ * V₀ = 1)
    (hinj : Function.Injective lam₀) (hgap : 0 < minSpectralGap lam₀)
    (hlam₀ : ∀ k : n, 0 ≤ lam₀ k) (hlam₀_zero : lam₀ j₀ = 0)
    (hA₁_symm : A₁.IsSymm) (hA₁_zero : A₁ *ᵥ (fun i ↦ V₀ i j₀) = 0)
    (hA₁ : ‖A₁‖ < minSpectralGap lam₀ / 6) (hj : j ≠ j₀) :
    ⟪bamiehUnitEigenvector V₀ A₁ lam₀ j 1, WithLp.toLp 2 (fun i ↦ V₀ i j₀)⟫ = 0 := by
  let v₀ : n → ℝ := fun i ↦ V₀ i j₀
  let v₁ := bamiehUnitEigenvector V₀ A₁ lam₀ j 1
  let lam₁ := bamiehEigenvalue V₀ A₁ lam₀ j 1
  have hM_symm : (A₀ + A₁).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, (isSymm_of_eigenbasis hA₀ hV₀).eq, hA₁_symm.eq]
  have hM_v₀ : (A₀ + A₁) *ᵥ v₀ = 0 := by
    rw [Matrix.add_mulVec, eigenbasis_mulVec_col hA₀ j₀, hlam₀_zero, zero_smul, hA₁_zero, add_zero]
  have hlam₁_pos : 0 < lam₁ := by
    linarith [bamiehEigenvalue_gt_two_thirds_gap hA₀ hV₀ hinj hgap hlam₀ hlam₀_zero hA₁ hj]
  have hdot : lam₁ * dotProduct v₀ v₁.ofLp = 0 := by
    calc lam₁ * dotProduct v₀ v₁.ofLp = dotProduct v₀ (lam₁ • v₁.ofLp) := by
          rw [dotProduct_smul, smul_eq_mul]
      _ = dotProduct v₀ ((A₀ + A₁) *ᵥ v₁.ofLp) := by
          rw [(bamieh_eigenpair_explicit_error_bound hA₀ hV₀ hinj hgap hA₁ j).2.1]
      _ = dotProduct ((A₀ + A₁)ᵀ *ᵥ v₀) v₁.ofLp := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = 0 := by rw [hM_symm.eq, hM_v₀, zero_dotProduct]
  have hinner : ⟪v₁, WithLp.toLp 2 v₀⟫ = dotProduct v₀ v₁.ofLp := by
    simp [PiLp.inner_apply, dotProduct]
  rw [hinner]
  exact (mul_eq_zero.mp hdot).resolve_left hlam₁_pos.ne'

private lemma cauchySolution_zero_mode_sub_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A₀ V₀ A₁ : Matrix n n ℝ} {lam₀ : n → ℝ} {j₀ : n}
    (hA₀ : A₀ * V₀ = V₀ * Matrix.diagonal lam₀) (hV₀ : V₀ᵀ * V₀ = 1)
    (hgap : 0 < minSpectralGap lam₀) (hlam₀_zero : lam₀ j₀ = 0)
    (hA₁_zero : A₁ *ᵥ (fun i ↦ V₀ i j₀) = 0) (hA₁ : ‖A₁‖ ≤ minSpectralGap lam₀ / 6) (t : ℝ) :
    cauchySolution A₀ (bamiehUnitEigenvector V₀ A₁ lam₀ j₀ 1) t -
      cauchySolution (A₀ + A₁) (bamiehUnitEigenvector V₀ A₁ lam₀ j₀ 1) t = 0 := by
  have hA₀_v₀ : A₀ *ᵥ (WithLp.toLp 2 (fun i ↦ V₀ i j₀)).ofLp =
      (0 : ℝ) • (WithLp.toLp 2 (fun i ↦ V₀ i j₀)).ofLp := by
    simpa [hlam₀_zero] using eigenbasis_mulVec_col hA₀ j₀
  have hM_v₀ : (A₀ + A₁) *ᵥ (WithLp.toLp 2 (fun i ↦ V₀ i j₀)).ofLp =
      (0 : ℝ) • (WithLp.toLp 2 (fun i ↦ V₀ i j₀)).ofLp := by
    rw [Matrix.add_mulVec, hA₀_v₀, zero_smul, zero_add]; exact hA₁_zero
  rw [bamiehUnitEigenvector_eq_of_mulVec_zero hV₀ hgap hA₁ hA₁_zero,
    cauchySolution_of_mulVec_eq hA₀_v₀ t, cauchySolution_of_mulVec_eq hM_v₀ t, sub_self]

/-- **Theorem 3.9 (Exponential-Decay Bound)**: under simple spectrum (`Function.Injective lam₀`),
positive spectral gap (`0 < minSpectralGap lam₀`), nonnegative unperturbed eigenvalues with a
simple zero mode `lam₀ j₀ = 0` annihilated by the symmetric perturbation `A₁`, and
`‖A₁‖ < minSpectralGap lam₀ / 6`, the Bamieh constants `C_γ = 4` and `C_w = 24 / d_min` yield
the exact exponential-decay estimate of Theorem 3.9 for all `t ≥ 0`. -/
theorem theorem39_exponential_decay_bound {n : Type*} [Fintype n] [DecidableEq n]
    {A₀ V₀ A₁ : Matrix n n ℝ} {lam₀ : n → ℝ} {j₀ : n}
    (hA₀ : A₀ * V₀ = V₀ * Matrix.diagonal lam₀) (hV₀ : V₀ᵀ * V₀ = 1)
    (hinj : Function.Injective lam₀) (hgap : 0 < minSpectralGap lam₀)
    (hlam₀ : ∀ j : n, 0 ≤ lam₀ j) (hlam₀_zero : lam₀ j₀ = 0)
    (hA₁_symm : A₁.IsSymm) (hA₁_zero : A₁ *ᵥ (fun i ↦ V₀ i j₀) = 0)
    (hA₁ : ‖A₁‖ < minSpectralGap lam₀ / 6)
    {u₀ : EuclideanSpace ℝ n} {α : n → ℝ}
    (hu₀ : u₀ = ∑ j : n, α j • bamiehUnitEigenvector V₀ A₁ lam₀ j 1)
    {γ_pos : ℝ}
    (hγ_pos : ∀ j : n, j ≠ j₀ → γ_pos ≤ bamiehEigenvalue V₀ A₁ lam₀ j 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖cauchySolution A₀ u₀ t - cauchySolution (A₀ + A₁) u₀ t‖ ≤
      (Real.exp (-γ_pos * t) *
          psiErrorFactor (24 / minSpectralGap lam₀) ‖A₁‖ (minSpectralGap lam₀) +
        2 * Real.exp (-psiErrorFactor 4 ‖A₁‖ (minSpectralGap lam₀) * t)) *
        (∑ j : n, |α j|) := by
  let d := minSpectralGap lam₀
  let Ψ_w := psiErrorFactor (24 / d) ‖A₁‖ d
  let Ψ_γ := psiErrorFactor 4 ‖A₁‖ d
  have hΨw_nn : 0 ≤ Ψ_w := by dsimp [Ψ_w, psiErrorFactor]; positivity
  have hΨγ_lt : Ψ_γ < d / 3 := psiErrorFactor_four_lt_third hgap (norm_nonneg A₁) hA₁
  have hd_le : ∀ j : n, j ≠ j₀ → d ≤ lam₀ j := fun j hj ↦ by
    have hle := minSpectralGap_le_abs_sub (hinj.ne hj)
    rwa [hlam₀_zero, sub_zero, abs_of_nonneg (hlam₀ j)] at hle
  rw [hu₀, cauchySolution_sum, cauchySolution_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [cauchySolution_smul, cauchySolution_smul, ← smul_sub, norm_smul, Real.norm_eq_abs,
    mul_comm _ (|α j|)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  by_cases hj : j = j₀
  · subst hj
    rw [cauchySolution_zero_mode_sub_eq_zero hA₀ hV₀ hgap hlam₀_zero hA₁_zero hA₁.le t, norm_zero]
    positivity
  · let v₀ : EuclideanSpace ℝ n := WithLp.toLp 2 (fun i ↦ V₀ i j)
    let v₁ := bamiehUnitEigenvector V₀ A₁ lam₀ j 1
    let lam₁ := bamiehEigenvalue V₀ A₁ lam₀ j 1
    have hb := bamieh_eigenpair_explicit_error_bound hA₀ hV₀ hinj hgap hA₁ j
    have hlam₁_gt := bamiehEigenvalue_gt_two_thirds_gap hA₀ hV₀ hinj hgap hlam₀ hlam₀_zero hA₁ hj
    have horth := bamiehUnitEigenvector_inner_zero_mode_eq_zero hA₀ hV₀ hinj hgap hlam₀ hlam₀_zero
      hA₁_symm hA₁_zero hA₁ hj
    have hsol₁ : cauchySolution (A₀ + A₁) v₁ t = Real.exp (-lam₁ * t) • v₁ := by
      rw [cauchySolution_of_mulVec_eq hb.2.1 t]; congr 2; ring
    have hsplit : cauchySolution A₀ v₁ t - cauchySolution (A₀ + A₁) v₁ t =
        Real.exp (-lam₁ * t) • (v₀ - v₁) +
          (cauchySolution A₀ v₁ t - Real.exp (-lam₁ * t) • v₀) := by
      rw [hsol₁, smul_sub]; abel
    have hterm₁ : ‖Real.exp (-lam₁ * t) • (v₀ - v₁)‖ ≤ Real.exp (-γ_pos * t) * Ψ_w := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_sub_rev]
      exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hγ_pos j hj])) hb.2.2.2.2.2
        (norm_nonneg _) (Real.exp_pos _).le
    have hA₀_v₁ : ‖cauchySolution A₀ v₁ t‖ ≤ Real.exp (-Ψ_γ * t) := by
      have hcontr := norm_cauchySolution_le_exp_of_orth_ker hA₀ hV₀ hd_le horth ht
      rw [hb.2.2.1, mul_one] at hcontr
      exact hcontr.trans (Real.exp_le_exp.mpr (by nlinarith [hΨγ_lt, hgap]))
    have hv₀_exp : ‖Real.exp (-lam₁ * t) • v₀‖ ≤ Real.exp (-Ψ_γ * t) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        euclidean_col_norm_eq_one hV₀ j, mul_one]
      exact Real.exp_le_exp.mpr (by nlinarith [hΨγ_lt, hlam₁_gt, hgap])
    calc ‖cauchySolution A₀ v₁ t - cauchySolution (A₀ + A₁) v₁ t‖
        = ‖Real.exp (-lam₁ * t) • (v₀ - v₁) +
            (cauchySolution A₀ v₁ t - Real.exp (-lam₁ * t) • v₀)‖ := by rw [hsplit]
      _ ≤ ‖Real.exp (-lam₁ * t) • (v₀ - v₁)‖ +
            ‖cauchySolution A₀ v₁ t - Real.exp (-lam₁ * t) • v₀‖ := norm_add_le _ _
      _ ≤ Real.exp (-γ_pos * t) * Ψ_w + 2 * Real.exp (-Ψ_γ * t) :=
          add_le_add hterm₁ ((norm_sub_le _ _).trans (by linarith))

/-- Asymptotic convergence of the heat-equation discrepancy to `0` as `t → ∞` under the
hypotheses of Theorem 3.9 (`theorem39_exponential_decay_bound`). -/
theorem tendsto_norm_cauchySolution_sub_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A₀ V₀ A₁ : Matrix n n ℝ} {lam₀ : n → ℝ} {j₀ : n}
    (hA₀ : A₀ * V₀ = V₀ * Matrix.diagonal lam₀) (hV₀ : V₀ᵀ * V₀ = 1)
    (hinj : Function.Injective lam₀) (hgap : 0 < minSpectralGap lam₀)
    (hlam₀ : ∀ j : n, 0 ≤ lam₀ j) (hlam₀_zero : lam₀ j₀ = 0)
    (hA₁_symm : A₁.IsSymm) (hA₁_zero : A₁ *ᵥ (fun i ↦ V₀ i j₀) = 0)
    (hA₁ : ‖A₁‖ < minSpectralGap lam₀ / 6)
    {u₀ : EuclideanSpace ℝ n} {α : n → ℝ}
    (hu₀ : u₀ = ∑ j : n, α j • bamiehUnitEigenvector V₀ A₁ lam₀ j 1) :
    Filter.Tendsto (fun t ↦ ‖cauchySolution A₀ u₀ t - cauchySolution (A₀ + A₁) u₀ t‖)
      Filter.atTop (nhds 0) := by
  by_cases hzero : A₁ = 0
  · subst hzero; simp only [add_zero, sub_self, norm_zero]; exact tendsto_const_nhds
  · have hnorm_pos : 0 < ‖A₁‖ := norm_pos_iff.mpr hzero
    let d := minSpectralGap lam₀
    have hexp : ∀ {c : ℝ}, 0 < c →
        Filter.Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) Filter.atTop (nhds 0) := fun hc ↦
      Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) Filter.tendsto_id)
    have h1 := (hexp (by linarith : (0 : ℝ) < 2 / 3 * d)).mul_const
      (psiErrorFactor (24 / d) ‖A₁‖ d)
    have h2 := (hexp (show 0 < psiErrorFactor 4 ‖A₁‖ d by
      rw [psiErrorFactor_def]; positivity)).const_mul (2 : ℝ)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (h1.add h2).mul_const (∑ j : n, |α j|))
    have hγ_le : ∀ j : n, j ≠ j₀ → 2 / 3 * d ≤ bamiehEigenvalue V₀ A₁ lam₀ j 1 := fun j hj ↦
      (bamiehEigenvalue_gt_two_thirds_gap hA₀ hV₀ hinj hgap hlam₀ hlam₀_zero hA₁ hj).le
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    simpa [neg_mul] using
      theorem39_exponential_decay_bound hA₀ hV₀ hinj hgap hlam₀ hlam₀_zero hA₁_symm
        hA₁_zero hA₁ hu₀ hγ_le ht

/-- The constant-one vector lies in the kernel of every `kernelLaplacian K`. -/
theorem kernelLaplacian_mulVec_const_one {V : Type*} [Fintype V] [DecidableEq V]
    (K : V → V → ℝ) :
    kernelLaplacian K *ᵥ (fun _ ↦ (1 : ℝ)) = 0 :=
  kernelLaplacian_mulVec_const_eq_zero K 1

private lemma exists_zero_eigenvalue_mulVec_sub_zero {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {M₀ M₁ V₀ : Matrix n n ℝ} {lam₀ : n → ℝ}
    (hM₀ : M₀ * V₀ = V₀ * Matrix.diagonal lam₀) (hV₀ : V₀ᵀ * V₀ = 1)
    (hinj : Function.Injective lam₀)
    (hM₀_one : M₀ *ᵥ (fun _ ↦ (1 : ℝ)) = 0) (hM₁_one : M₁ *ᵥ (fun _ ↦ (1 : ℝ)) = 0) :
    ∃ j₀ : n, lam₀ j₀ = 0 ∧ (M₁ - M₀) *ᵥ (fun i ↦ V₀ i j₀) = 0 := by
  let oneVec : n → ℝ := fun _ ↦ 1
  let c : n → ℝ := V₀ᵀ *ᵥ oneVec
  have hone_eq : oneVec = V₀ *ᵥ c := by
    dsimp [c]; rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp hV₀, Matrix.one_mulVec]
  have hdiag : ∀ j : n, lam₀ j * c j = 0 := fun j ↦ by
    have hmul : V₀ᵀ *ᵥ (M₀ *ᵥ oneVec) = Matrix.diagonal lam₀ *ᵥ c := by
      calc V₀ᵀ *ᵥ (M₀ *ᵥ oneVec) = (V₀ᵀ * (M₀ * V₀)) *ᵥ c := by
            rw [hone_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Matrix.diagonal lam₀ *ᵥ c := by rw [hM₀, ← Matrix.mul_assoc, hV₀, Matrix.one_mul]
    have h0 : (Matrix.diagonal lam₀ *ᵥ c) j = 0 := by
      rw [← hmul, hM₀_one, Matrix.mulVec_zero, Pi.zero_apply]
    simpa [Matrix.mulVec_diagonal] using h0
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : n, c j₀ ≠ 0 := by
    by_contra! hall
    obtain ⟨i₀⟩ := ‹Nonempty n›
    have hc0 : c = 0 := funext hall
    have h1 := congrFun hone_eq i₀
    rw [hc0, Matrix.mulVec_zero, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have hlam₀_zero : lam₀ j₀ = 0 := (mul_eq_zero.mp (hdiag j₀)).resolve_right hj₀
  have hc_other : ∀ j : n, j ≠ j₀ → c j = 0 := fun j hj ↦
    (mul_eq_zero.mp (hdiag j)).resolve_left (by rw [← hlam₀_zero]; exact hinj.ne hj)
  have hcol_eq : (fun i ↦ V₀ i j₀) = (c j₀)⁻¹ • oneVec := by
    ext i
    have hi := congrFun hone_eq i
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j₀
      (fun j _ hj ↦ by rw [hc_other j hj, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ j₀) h)] at hi
    change V₀ i j₀ = (c j₀)⁻¹ * 1
    rw [mul_one, ← mul_one (V₀ i j₀), ← mul_inv_cancel₀ hj₀, ← mul_assoc, ← hi, one_mul]
  exact ⟨j₀, hlam₀_zero, by
    rw [hcol_eq, Matrix.mulVec_smul, Matrix.sub_mulVec, hM₁_one, hM₀_one, sub_self, smul_zero]⟩

private lemma quotientUltrametricLaplacian_mulVec_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (ε α : ℝ) :
    @Matrix.mulVec _ _ ℝ _ (by classical infer_instance)
      (quotientUltrametricLaplacian G w ε α) (fun _ ↦ (1 : ℝ)) = 0 := by
  classical
  exact kernelLaplacian_mulVec_const_one
    (distPowerKernel (subdominantUltrametric (quotientDist G w ε)) α)

private lemma quotientParisiLaplacian_mulVec_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (ε α : ℝ) :
    @Matrix.mulVec _ _ ℝ _ (by classical infer_instance)
      (quotientParisiLaplacian G w ε α) (fun _ ↦ (1 : ℝ)) = 0 := by
  classical
  exact kernelLaplacian_mulVec_const_one (distPowerKernel (quotientDist G w ε) α)

/-- **Theorem 3.9 (Quotient-Graph Instantiation)**: exponential-decay heat-equation error estimate
between `quotientUltrametricLaplacian G w ε α` (`\overline{L}_ε`) and
`quotientParisiLaplacian G w ε α` (`\overline{H}_ε`) on `VrCluster G w ε`. -/
theorem theorem39_quotient_exponential_decay_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    (ε α : ℝ) [Fintype (VrCluster G w ε)] [DecidableEq (VrCluster G w ε)]
    {V₀ : Matrix (VrCluster G w ε) (VrCluster G w ε) ℝ} {lam₀ : VrCluster G w ε → ℝ}
    (hL₀ : quotientUltrametricLaplacian G w ε α * V₀ = V₀ * Matrix.diagonal lam₀)
    (hV₀ : V₀ᵀ * V₀ = 1) (hinj : Function.Injective lam₀)
    (hgap : 0 < minSpectralGap lam₀)
    (hB : ‖quotientPerturbationMatrix G w ε α‖ < minSpectralGap lam₀ / 6)
    {u₀ : EuclideanSpace ℝ (VrCluster G w ε)} {a : VrCluster G w ε → ℝ}
    (hu₀ : u₀ = ∑ j : VrCluster G w ε,
      a j • bamiehUnitEigenvector V₀ (quotientPerturbationMatrix G w ε α) lam₀ j 1)
    {lam_pos : ℝ}
    (hlam_pos : ∀ j : VrCluster G w ε, lam₀ j ≠ 0 →
      lam_pos ≤ bamiehEigenvalue V₀ (quotientPerturbationMatrix G w ε α) lam₀ j 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖cauchySolution (quotientUltrametricLaplacian G w ε α) u₀ t -
        cauchySolution (quotientParisiLaplacian G w ε α) u₀ t‖ ≤
      (Real.exp (-lam_pos * t) *
          psiErrorFactor (24 / minSpectralGap lam₀)
            ‖quotientPerturbationMatrix G w ε α‖ (minSpectralGap lam₀) +
        2 * Real.exp (-psiErrorFactor 4
          ‖quotientPerturbationMatrix G w ε α‖ (minSpectralGap lam₀) * t)) *
        (∑ j : VrCluster G w ε, |a j|) := by
  have : Nonempty (VrCluster G w ε) := hconn.nonempty.elim fun v ↦ ⟨vrClusterMk G w ε v⟩
  have hL_psd := posSemidef_quotientUltrametricLaplacian hconn hw ε α
  have hH_psd := posSemidef_quotientParisiLaplacian hconn hw ε α
  have hB_symm : (quotientPerturbationMatrix G w ε α).IsSymm := by
    rw [quotientPerturbationMatrix_def, Matrix.IsSymm, Matrix.transpose_sub,
      (Matrix.isHermitian_iff_isSymm.mp hH_psd.isHermitian).eq,
      (Matrix.isHermitian_iff_isSymm.mp hL_psd.isHermitian).eq]
  have hL_one : quotientUltrametricLaplacian G w ε α *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    convert quotientUltrametricLaplacian_mulVec_one G w ε α
  have hH_one : quotientParisiLaplacian G w ε α *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    convert quotientParisiLaplacian_mulVec_one G w ε α
  obtain ⟨j₀, hlam₀_zero, hB_zero⟩ :=
    exists_zero_eigenvalue_mulVec_sub_zero hL₀ hV₀ hinj hL_one hH_one
  have hsum_eq : quotientUltrametricLaplacian G w ε α + quotientPerturbationMatrix G w ε α =
      quotientParisiLaplacian G w ε α := by rw [quotientPerturbationMatrix_def, add_sub_cancel]
  simpa only [hsum_eq] using
    theorem39_exponential_decay_bound hL₀ hV₀ hinj hgap
      (eigenvalues_nonneg_of_posSemidef hL_psd hL₀ hV₀) hlam₀_zero hB_symm hB_zero hB hu₀
      (fun j hj ↦ hlam_pos j (by rw [← hlam₀_zero]; exact hinj.ne hj)) ht

/-- **Theorem 3.9 (Graph-Laplacian Instantiation)**: exponential-decay heat-equation error estimate
between the graph-distance Laplacian `distPowerLaplacian (G.weightedDist w) α` (`L_0`) and the
hierarchical Parisi operator `parisiOperator G w ε α` (`H_ε`) on `V`. -/
theorem theorem39_graph_exponential_decay_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    (ε α : ℝ)
    {V₀ : Matrix V V ℝ} {lam₀ : V → ℝ}
    (hL₀ : distPowerLaplacian (G.weightedDist w) α * V₀ = V₀ * Matrix.diagonal lam₀)
    (hV₀ : V₀ᵀ * V₀ = 1) (hinj : Function.Injective lam₀)
    (hgap : 0 < minSpectralGap lam₀)
    (hA : ‖parisiOperator G w ε α - distPowerLaplacian (G.weightedDist w) α‖ <
      minSpectralGap lam₀ / 6)
    {u₀ : EuclideanSpace ℝ V} {a : V → ℝ}
    (hu₀ : u₀ = ∑ j : V, a j •
      bamiehUnitEigenvector V₀
        (parisiOperator G w ε α - distPowerLaplacian (G.weightedDist w) α) lam₀ j 1)
    {γ_pos : ℝ}
    (hγ_pos : ∀ j : V, lam₀ j ≠ 0 →
      γ_pos ≤ bamiehEigenvalue V₀
        (parisiOperator G w ε α - distPowerLaplacian (G.weightedDist w) α) lam₀ j 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖cauchySolution (distPowerLaplacian (G.weightedDist w) α) u₀ t -
        cauchySolution (parisiOperator G w ε α) u₀ t‖ ≤
      (Real.exp (-γ_pos * t) *
          psiErrorFactor (24 / minSpectralGap lam₀)
            ‖parisiOperator G w ε α - distPowerLaplacian (G.weightedDist w) α‖
            (minSpectralGap lam₀) +
        2 * Real.exp (-psiErrorFactor 4
          ‖parisiOperator G w ε α - distPowerLaplacian (G.weightedDist w) α‖
          (minSpectralGap lam₀) * t)) *
        (∑ j : V, |a j|) := by
  have : Nonempty V := hconn.nonempty
  have hL_psd := posSemidef_distPowerLaplacian (isFiniteMetricOn_weightedDist hconn hw) α
  have hA_symm : (parisiOperator G w ε α - distPowerLaplacian (G.weightedDist w) α).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, (isSymm_parisiOperator hw ε α).eq,
      (Matrix.isHermitian_iff_isSymm.mp hL_psd.isHermitian).eq]
  obtain ⟨j₀, hlam₀_zero, hA_zero⟩ := exists_zero_eigenvalue_mulVec_sub_zero hL₀ hV₀ hinj
    (kernelLaplacian_mulVec_const_one (distPowerKernel (G.weightedDist w) α))
    (kernelLaplacian_mulVec_const_one (distPowerKernel (localUltrametric G w ε) α))
  simpa only [add_sub_cancel] using
    theorem39_exponential_decay_bound hL₀ hV₀ hinj hgap
      (eigenvalues_nonneg_of_posSemidef hL_psd hL₀ hV₀) hlam₀_zero hA_symm hA_zero hA hu₀
      (fun j hj ↦ hγ_pos j (by rw [← hlam₀_zero]; exact hinj.ne hj)) ht

/-- Non-vacuity witness for `theorem39_exponential_decay_bound`: on `Fin 2`, the genuine symmetric
positive-semidefinite distance-power graph Laplacians for inter-vertex distances `20` and `18`
(`d_min = 1 / 10`, `‖H_ε - L₀‖ = 1 / 90 < d_min / 6`) simultaneously satisfy every hypothesis of
`theorem39_exponential_decay_bound` with strictly positive decay rates `γ_pos = 1 / 15 > 0` and
`Ψ_γ = 2 / 75 > 0`, confirming Theorem 3.9 for all `t ≥ 0`. -/
theorem theorem39_nonvacuity_witness :
    ∃ (L₀ H_ε V₀ : Matrix (Fin 2) (Fin 2) ℝ) (lam₀ : Fin 2 → ℝ) (j₀ : Fin 2)
      (u₀ : EuclideanSpace ℝ (Fin 2)) (α : Fin 2 → ℝ) (γ_pos : ℝ),
      L₀.IsSymm ∧ L₀.PosSemidef ∧ H_ε.IsSymm ∧ H_ε.PosSemidef ∧
      (H_ε - L₀).IsSymm ∧ (H_ε - L₀).PosSemidef ∧
      L₀ * V₀ = V₀ * Matrix.diagonal lam₀ ∧ V₀ᵀ * V₀ = 1 ∧
      Function.Injective lam₀ ∧ 0 < minSpectralGap lam₀ ∧
      (∀ j : Fin 2, 0 ≤ lam₀ j) ∧ lam₀ j₀ = 0 ∧
      (H_ε - L₀) *ᵥ (fun i ↦ V₀ i j₀) = 0 ∧
      0 < ‖H_ε - L₀‖ ∧ ‖H_ε - L₀‖ < minSpectralGap lam₀ / 6 ∧
      u₀ = ∑ j : Fin 2, α j • bamiehUnitEigenvector V₀ (H_ε - L₀) lam₀ j 1 ∧
      ‖u₀‖ = 1 ∧ (∑ j : Fin 2, |α j|) = 1 ∧ 0 < γ_pos ∧
      (∀ j : Fin 2, j ≠ j₀ → γ_pos ≤ bamiehEigenvalue V₀ (H_ε - L₀) lam₀ j 1) ∧
      0 < psiErrorFactor 4 ‖H_ε - L₀‖ (minSpectralGap lam₀) ∧
      ∀ t : ℝ, 0 ≤ t →
        ‖cauchySolution L₀ u₀ t - cauchySolution H_ε u₀ t‖ ≤
          (Real.exp (-γ_pos * t) *
              psiErrorFactor (24 / minSpectralGap lam₀) ‖H_ε - L₀‖ (minSpectralGap lam₀) +
            2 * Real.exp (-psiErrorFactor 4 ‖H_ε - L₀‖ (minSpectralGap lam₀) * t)) *
          (∑ j : Fin 2, |α j|) := by
  let d₀ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 20
  let d₁ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 18
  let dB : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 180
  let L₀ : Matrix (Fin 2) (Fin 2) ℝ := distPowerLaplacian d₀ 1
  let H_ε : Matrix (Fin 2) (Fin 2) ℝ := distPowerLaplacian d₁ 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := H_ε - L₀
  have hpsd_of : ∀ (c : ℝ), 0 ≤ c →
      (distPowerLaplacian (fun i j : Fin 2 ↦ if i = j then 0 else c) 1).PosSemidef := fun c hc ↦
    posSemidef_kernelLaplacian (distPowerKernel_symm (fun i j ↦ by simp [eq_comm]) 1)
      fun i j hij ↦ by rw [distPowerKernel_of_ne _ 1 hij]; simp only [hij, ↓reduceIte]; positivity
  have hL₀_psd : L₀.PosSemidef := hpsd_of 20 (by norm_num)
  have hH_psd : H_ε.PosSemidef := hpsd_of 18 (by norm_num)
  have hB_eq : B = distPowerLaplacian dB 1 := by
    ext i j
    change kernelLaplacian (distPowerKernel d₁ 1) i j -
        kernelLaplacian (distPowerKernel d₀ 1) i j =
      kernelLaplacian (distPowerKernel dB 1) i j
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, d₀, d₁, dB] <;> ring
  have hB_psd : B.PosSemidef := by rw [hB_eq]; exact hpsd_of 180 (by norm_num)
  have hB_symm : B.IsSymm := Matrix.isHermitian_iff_isSymm.mp hB_psd.isHermitian
  have hB_entries : ∀ i j : Fin 2, B i j = if i = j then 1 / 180 else -(1 / 180) := fun i j ↦ by
    rw [hB_eq]; change kernelLaplacian (distPowerKernel dB 1) i j = _
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, distPowerKernel_diag, distPowerKernel_of_ne, dB] <;> norm_num
  have hB_norm : ‖B‖ = 1 / 90 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp <| by
    rw [← real_inner_self_eq_norm_sq B, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_two, hB_entries]; norm_num
  let s : ℝ := Real.sqrt 2
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let V₀ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / s, 1 / s; 1 / s, -1 / s]
  let lam₀ : Fin 2 → ℝ := ![0, 1 / 10]
  have hV₀_orth : V₀ᵀ * V₀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V₀, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> nlinarith [hs_sq]
  have hL₀_V₀ : L₀ * V₀ = V₀ * Matrix.diagonal lam₀ := by
    ext i j; change (kernelLaplacian (distPowerKernel d₀ 1) * V₀) i j = _
    fin_cases i <;> fin_cases j <;>
      simp [V₀, lam₀, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
        distPowerKernel_diag, distPowerKernel_of_ne, d₀] <;> ring
  have hinj : Function.Injective lam₀ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | norm_num [lam₀] at hab
  have hgap : minSpectralGap lam₀ = 1 / 10 := le_antisymm
    ((minSpectralGap_le_abs_sub (by norm_num [lam₀] : lam₀ 0 ≠
      lam₀ 1)).trans_eq (by norm_num [lam₀]))
    (by
      classical rw [minSpectralGap_def]; split_ifs with h
      · refine Finset.le_inf' _ _ fun ⟨a, b⟩ hp ↦ ?_
        have hne := (Finset.mem_filter.mp hp).2; fin_cases a <;> fin_cases b <;> simp_all [lam₀]
      · exact absurd ⟨(0, 1), by norm_num [lam₀]⟩ h)
  have hgap_pos : 0 < minSpectralGap lam₀ := by rw [hgap]; norm_num
  have hB_lt : ‖B‖ < minSpectralGap lam₀ / 6 := by rw [hB_norm, hgap]; norm_num
  have hlam₀_nn : ∀ j : Fin 2, 0 ≤ lam₀ j := fun j ↦ by fin_cases j <;> norm_num [lam₀]
  have hB_zero : B *ᵥ (fun i ↦ V₀ i 0) = 0 := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hB_entries, V₀]
  let α : Fin 2 → ℝ := ![0, 1]
  let u₀ := ∑ j : Fin 2, α j • bamiehUnitEigenvector V₀ B lam₀ j 1
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [show u₀ = bamiehUnitEigenvector V₀ B lam₀ 1 1 by simp [u₀, α, Fin.sum_univ_two]]
    exact (bamieh_eigenpair_explicit_error_bound hL₀_V₀ hV₀_orth hinj hgap_pos hB_lt 1).2.2.1
  have hγ_le : ∀ j : Fin 2, j ≠ 0 → (1 / 15 : ℝ) ≤ bamiehEigenvalue V₀ B lam₀ j 1 := fun j hj ↦ by
    have hgt := bamiehEigenvalue_gt_two_thirds_gap hL₀_V₀ hV₀_orth hinj hgap_pos hlam₀_nn
      (by norm_num [lam₀]) hB_lt hj
    rw [hgap] at hgt; linarith
  have hsum_eq : L₀ + B = H_ε := add_sub_cancel L₀ H_ε
  refine ⟨L₀, H_ε, V₀, lam₀, 0, u₀, α, 1 / 15,
    Matrix.isHermitian_iff_isSymm.mp hL₀_psd.isHermitian, hL₀_psd,
    Matrix.isHermitian_iff_isSymm.mp hH_psd.isHermitian, hH_psd, hB_symm, hB_psd,
    hL₀_V₀, hV₀_orth, hinj, hgap_pos, hlam₀_nn, by norm_num [lam₀], hB_zero,
    by rw [hB_norm]; norm_num, hB_lt, rfl, hu₀_norm, by simp [α, Fin.sum_univ_two],
    by norm_num, hγ_le, by rw [psiErrorFactor_def, hB_norm, hgap]; norm_num, fun t ht ↦ ?_⟩
  simpa only [hsum_eq] using
    theorem39_exponential_decay_bound hL₀_V₀ hV₀_orth hinj hgap_pos hlam₀_nn
      (by norm_num [lam₀]) hB_symm hB_zero hB_lt rfl hγ_le ht

/-! ### Sharp modal and Duhamel heat-equation error bounds -/

/-- Exact Lipschitz decay bound for scalar exponentials:
`|exp(-a t) - exp(-b t)| ≤ t |a - b| exp(-min(a, b) t)` for all `a, b : ℝ` and `t ≥ 0`. -/
theorem abs_exp_neg_sub_exp_neg_le {a b t : ℝ} (ht : 0 ≤ t) :
    |Real.exp (-a * t) - Real.exp (-b * t)| ≤ t * |a - b| * Real.exp (-(min a b) * t) := by
  have hle : ∀ {x y : ℝ}, x ≤ y →
      |Real.exp (-x * t) - Real.exp (-y * t)| ≤ t * |x - y| * Real.exp (-(min x y) * t) := by
    intro x y hxy
    have habs : |x - y| = y - x := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))), min_eq_left hxy, habs]
    have hfac : Real.exp (-x * t) - Real.exp (-y * t) =
        Real.exp (-x * t) * (1 - Real.exp (-(y - x) * t)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have h1 : 1 - Real.exp (-(y - x) * t) ≤ t * (y - x) := by
      linarith [Real.add_one_le_exp (-(y - x) * t)]
    rw [hfac]
    calc Real.exp (-x * t) * (1 - Real.exp (-(y - x) * t))
        ≤ Real.exp (-x * t) * (t * (y - x)) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = t * (y - x) * Real.exp (-x * t) := by ring
  rcases le_total a b with hab | hba
  · exact hle hab
  · rw [abs_sub_comm, abs_sub_comm a b, min_comm]; exact hle hba

private lemma posSemidef_of_eigenbasis {n : Type*} [Fintype n] [DecidableEq n]
    {M₀ V₀ : Matrix n n ℝ} {lam₀ : n → ℝ}
    (hM₀ : M₀ * V₀ = V₀ * Matrix.diagonal lam₀) (hV₀ : V₀ᵀ * V₀ = 1)
    (hlam₀ : ∀ j : n, 0 ≤ lam₀ j) : M₀.PosSemidef := by
  have hM₀_eq : M₀ = V₀ * Matrix.diagonal lam₀ * V₀ᵀ := by
    calc M₀ = M₀ * (V₀ * V₀ᵀ) := by rw [mul_eq_one_comm.mp hV₀, Matrix.mul_one]
      _ = (M₀ * V₀) * V₀ᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = V₀ * Matrix.diagonal lam₀ * V₀ᵀ := by rw [hM₀]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_of_eigenbasis hM₀ hV₀)) fun x ↦ ?_
  rw [hM₀_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change 0 ≤ dotProduct x (V₀ *ᵥ (Matrix.diagonal lam₀ *ᵥ (V₀ᵀ *ᵥ x)))
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  simp only [Matrix.mulVec_diagonal]
  nlinarith [hlam₀ j, mul_self_nonneg ((V₀ᵀ *ᵥ x) j)]

/-- Sharp modal heat-equation error bound: given an orthonormal eigenbasis `V₀` of `M₀` with
eigenvalues `lam₀ ≥ 0`, eigenpairs `(lam₁ j, v₁ j)` of `M₁`, and initial condition
`u₀ = ∑ j, α j • v₁ j`, for all `t ≥ 0`:
`‖cauchySolution M₀ u₀ t - cauchySolution M₁ u₀ t‖ ≤
  ∑ j, |α j| * ((1 + exp(-lam₁ j * t)) * ‖v₁ j - v_{0, j}‖ +
    t * |lam₁ j - lam₀ j| * exp(-min(lam₀ j, lam₁ j) * t))`. -/
theorem norm_cauchySolution_sub_le_eigenpair {n : Type*} [Fintype n] [DecidableEq n]
    {M₀ V₀ M₁ : Matrix n n ℝ} {lam₀ lam₁ : n → ℝ} {v₁ : n → EuclideanSpace ℝ n}
    (hM₀ : M₀ * V₀ = V₀ * Matrix.diagonal lam₀) (hV₀ : V₀ᵀ * V₀ = 1)
    (hlam₀ : ∀ j : n, 0 ≤ lam₀ j)
    (hM₁ : ∀ j : n, M₁ *ᵥ (v₁ j).ofLp = lam₁ j • (v₁ j).ofLp)
    {u₀ : EuclideanSpace ℝ n} {α : n → ℝ} (hu₀ : u₀ = ∑ j : n, α j • v₁ j)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖cauchySolution M₀ u₀ t - cauchySolution M₁ u₀ t‖ ≤
      ∑ j : n, |α j| *
        ((1 + Real.exp (-lam₁ j * t)) * ‖v₁ j - WithLp.toLp 2 (fun i ↦ V₀ i j)‖ +
          t * |lam₁ j - lam₀ j| * Real.exp (-(min (lam₀ j) (lam₁ j)) * t)) := by
  have hM₀_psd : M₀.PosSemidef := posSemidef_of_eigenbasis hM₀ hV₀ hlam₀
  rw [hu₀, cauchySolution_sum, cauchySolution_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [cauchySolution_smul, cauchySolution_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  let v₀ : EuclideanSpace ℝ n := WithLp.toLp 2 (fun i ↦ V₀ i j)
  have hlin : cauchySolution M₀ (v₁ j) t - cauchySolution M₀ v₀ t =
      cauchySolution M₀ (v₁ j - v₀) t := by ext i; simp [cauchySolution, Matrix.mulVec_sub]
  have hsplit : cauchySolution M₀ (v₁ j) t - cauchySolution M₁ (v₁ j) t =
      cauchySolution M₀ (v₁ j - v₀) t +
        (Real.exp (-lam₀ j * t) - Real.exp (-lam₁ j * t)) • v₀ +
        Real.exp (-lam₁ j * t) • (v₀ - v₁ j) := by
    rw [← hlin, cauchySolution_of_mulVec_eq (v := v₀) (eigenbasis_mulVec_col hM₀ j) t,
      cauchySolution_of_mulVec_eq (hM₁ j) t, show -t * lam₀ j = -lam₀ j * t by ring,
      show -t * lam₁ j = -lam₁ j * t by ring, sub_smul, smul_sub]; abel
  have h1 := norm_cauchySolution_le_of_posSemidef hM₀_psd (v₁ j - v₀) ht
  have h2 : ‖(Real.exp (-lam₀ j * t) - Real.exp (-lam₁ j * t)) • v₀‖ ≤
      t * |lam₁ j - lam₀ j| * Real.exp (-(min (lam₀ j) (lam₁ j)) * t) := by
    rw [norm_smul, Real.norm_eq_abs, euclidean_col_norm_eq_one hV₀ j, mul_one, abs_sub_comm,
      min_comm]
    exact abs_exp_neg_sub_exp_neg_le ht
  have h3 : ‖Real.exp (-lam₁ j * t) • (v₀ - v₁ j)‖ = Real.exp (-lam₁ j * t) * ‖v₁ j - v₀‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_sub_rev]
  calc ‖cauchySolution M₀ (v₁ j) t - cauchySolution M₁ (v₁ j) t‖
      = ‖cauchySolution M₀ (v₁ j - v₀) t +
          (Real.exp (-lam₀ j * t) - Real.exp (-lam₁ j * t)) • v₀ +
          Real.exp (-lam₁ j * t) • (v₀ - v₁ j)‖ := by rw [hsplit]
    _ ≤ ‖cauchySolution M₀ (v₁ j - v₀) t +
          (Real.exp (-lam₀ j * t) - Real.exp (-lam₁ j * t)) • v₀‖ +
          ‖Real.exp (-lam₁ j * t) • (v₀ - v₁ j)‖ := norm_add_le _ _
    _ ≤ ‖cauchySolution M₀ (v₁ j - v₀) t‖ +
          ‖(Real.exp (-lam₀ j * t) - Real.exp (-lam₁ j * t)) • v₀‖ +
          ‖Real.exp (-lam₁ j * t) • (v₀ - v₁ j)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖v₁ j - v₀‖ + t * |lam₁ j - lam₀ j| * Real.exp (-(min (lam₀ j) (lam₁ j)) * t) +
          Real.exp (-lam₁ j * t) * ‖v₁ j - v₀‖ := by rw [h3]; gcongr
    _ = (1 + Real.exp (-lam₁ j * t)) * ‖v₁ j - v₀‖ +
          t * |lam₁ j - lam₀ j| * Real.exp (-(min (lam₀ j) (lam₁ j)) * t) := by ring

/-- Sharp exponentially decaying modal heat-equation error bound under the common-kernel
hypothesis of Theorem 3.9: whenever `lam₀ j₀ = 0`, `A₁` is symmetric and annihilates column `j₀`
of `V₀`, `‖A₁‖ < minSpectralGap lam₀ / 6`, `∀ j ≠ j₀, lam₀_pos ≤ lam₀ j`, and
`∀ j ≠ j₀, γ_pos ≤ bamiehEigenvalue V₀ A₁ lam₀ j 1`, for all `t ≥ 0`:
`‖cauchySolution A₀ u₀ t - cauchySolution (A₀ + A₁) u₀ t‖ ≤
  ((exp(-lam₀_pos * t) + exp(-γ_pos * t)) * Ψ_w +
    t * exp(-min lam₀_pos γ_pos * t) * Ψ_γ) * ∑ j, |α j|`.
With `lam₀_pos = minSpectralGap lam₀ > 0` and `γ_pos = (2 / 3) * minSpectralGap lam₀ > 0`, the
bound decays exponentially to `0` as `t → ∞` and vanishes linearly as `‖A₁‖ → 0`. -/
theorem cauchySolution_sub_norm_le_psi {n : Type*} [Fintype n] [DecidableEq n]
    {A₀ V₀ A₁ : Matrix n n ℝ} {lam₀ : n → ℝ} {j₀ : n}
    (hA₀ : A₀ * V₀ = V₀ * Matrix.diagonal lam₀) (hV₀ : V₀ᵀ * V₀ = 1)
    (hinj : Function.Injective lam₀) (hgap : 0 < minSpectralGap lam₀)
    (hlam₀ : ∀ j : n, 0 ≤ lam₀ j) (hlam₀_zero : lam₀ j₀ = 0)
    (hA₁_symm : A₁.IsSymm) (hA₁_zero : A₁ *ᵥ (fun i ↦ V₀ i j₀) = 0)
    (hA₁ : ‖A₁‖ < minSpectralGap lam₀ / 6)
    {u₀ : EuclideanSpace ℝ n} {α : n → ℝ}
    (hu₀ : u₀ = ∑ j : n, α j • bamiehUnitEigenvector V₀ A₁ lam₀ j 1)
    {lam₀_pos γ_pos : ℝ}
    (hlam₀_pos : ∀ j : n, j ≠ j₀ → lam₀_pos ≤ lam₀ j)
    (hγ_pos : ∀ j : n, j ≠ j₀ → γ_pos ≤ bamiehEigenvalue V₀ A₁ lam₀ j 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖cauchySolution A₀ u₀ t - cauchySolution (A₀ + A₁) u₀ t‖ ≤
      ((Real.exp (-lam₀_pos * t) + Real.exp (-γ_pos * t)) *
          psiErrorFactor (24 / minSpectralGap lam₀) ‖A₁‖ (minSpectralGap lam₀) +
        t * Real.exp (-(min lam₀_pos γ_pos) * t) *
          psiErrorFactor 4 ‖A₁‖ (minSpectralGap lam₀)) * (∑ j : n, |α j|) := by
  let d := minSpectralGap lam₀
  let Ψ_w := psiErrorFactor (24 / d) ‖A₁‖ d
  let Ψ_γ := psiErrorFactor 4 ‖A₁‖ d
  have hΨw_nn : 0 ≤ Ψ_w := by dsimp [Ψ_w, psiErrorFactor]; positivity
  have hΨγ_nn : 0 ≤ Ψ_γ := by dsimp [Ψ_γ, psiErrorFactor]; positivity
  rw [hu₀, cauchySolution_sum, cauchySolution_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [cauchySolution_smul, cauchySolution_smul, ← smul_sub, norm_smul, Real.norm_eq_abs,
    mul_comm _ (|α j|)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  by_cases hj : j = j₀
  · subst hj
    rw [cauchySolution_zero_mode_sub_eq_zero hA₀ hV₀ hgap hlam₀_zero hA₁_zero hA₁.le t, norm_zero]
    positivity
  · let v₀ : EuclideanSpace ℝ n := WithLp.toLp 2 (fun i ↦ V₀ i j)
    let v₁ := bamiehUnitEigenvector V₀ A₁ lam₀ j 1
    let lam₁ := bamiehEigenvalue V₀ A₁ lam₀ j 1
    have hb := bamieh_eigenpair_explicit_error_bound hA₀ hV₀ hinj hgap hA₁ j
    have hlin : cauchySolution A₀ v₁ t - cauchySolution A₀ v₀ t =
      cauchySolution A₀ (v₁ - v₀) t := by
      ext i; simp [cauchySolution, Matrix.mulVec_sub]
    have hsplit : cauchySolution A₀ v₁ t - cauchySolution (A₀ + A₁) v₁ t =
        cauchySolution A₀ (v₁ - v₀) t + (Real.exp (-lam₀ j * t) - Real.exp (-lam₁ * t)) • v₀ +
          Real.exp (-lam₁ * t) • (v₀ - v₁) := by
      rw [← hlin, cauchySolution_of_mulVec_eq (v := v₀) (eigenbasis_mulVec_col hA₀ j) t,
        cauchySolution_of_mulVec_eq hb.2.1 t, show -t * lam₀ j = -lam₀ j * t by ring,
        show -t * lam₁ = -lam₁ * t by ring, sub_smul, smul_sub]; abel
    have horth_sub : ⟪v₁ - v₀, WithLp.toLp 2 (fun i ↦ V₀ i j₀)⟫ = 0 := by
      have hv₀ : ⟪v₀, WithLp.toLp 2 (fun i ↦ V₀ i j₀)⟫ = 0 := by
        have hij : (V₀ᵀ * V₀) j₀ j = 0 := by rw [hV₀, Matrix.one_apply_ne (Ne.symm hj)]
        simpa [PiLp.inner_apply, v₀, Matrix.mul_apply] using hij
      rw [inner_sub_left, bamiehUnitEigenvector_inner_zero_mode_eq_zero hA₀ hV₀ hinj hgap hlam₀
        hlam₀_zero hA₁_symm hA₁_zero hA₁ hj, hv₀, sub_zero]
    have h1 : ‖cauchySolution A₀ (v₁ - v₀) t‖ ≤ Real.exp (-lam₀_pos * t) * Ψ_w :=
      (norm_cauchySolution_le_exp_of_orth_ker hA₀ hV₀ hlam₀_pos horth_sub ht).trans
        (mul_le_mul_of_nonneg_left hb.2.2.2.2.2 (Real.exp_pos _).le)
    have h2 : ‖(Real.exp (-lam₀ j * t) - Real.exp (-lam₁ * t)) • v₀‖ ≤
        t * Real.exp (-(min lam₀_pos γ_pos) * t) * Ψ_γ := by
      rw [norm_smul, Real.norm_eq_abs, euclidean_col_norm_eq_one hV₀ j, mul_one, abs_sub_comm]
      have hmin_le : min lam₀_pos γ_pos ≤ min lam₁ (lam₀ j) :=
        le_min ((min_le_right _ _).trans (hγ_pos j hj)) ((min_le_left _ _).trans (hlam₀_pos j hj))
      have hexp_le := Real.exp_le_exp.mpr (by nlinarith : -(min lam₁ (lam₀ j)) * t ≤
        -(min lam₀_pos γ_pos) * t)
      have hlam_err : |lam₁ - lam₀ j| ≤ Ψ_γ := hb.2.2.2.1
      calc |Real.exp (-lam₁ * t) - Real.exp (-lam₀ j * t)|
          ≤ t * |lam₁ - lam₀ j| * Real.exp (-(min lam₁ (lam₀ j)) * t) :=
            abs_exp_neg_sub_exp_neg_le ht
        _ ≤ t * Ψ_γ * Real.exp (-(min lam₀_pos γ_pos) * t) := by gcongr
        _ = t * Real.exp (-(min lam₀_pos γ_pos) * t) * Ψ_γ := by ring
    have h3 : ‖Real.exp (-lam₁ * t) • (v₀ - v₁)‖ ≤ Real.exp (-γ_pos * t) * Ψ_w := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_sub_rev]
      exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hγ_pos j hj])) hb.2.2.2.2.2
        (norm_nonneg _) (Real.exp_pos _).le
    calc ‖cauchySolution A₀ v₁ t - cauchySolution (A₀ + A₁) v₁ t‖
        = ‖cauchySolution A₀ (v₁ - v₀) t + (Real.exp (-lam₀ j * t) - Real.exp (-lam₁ * t)) • v₀ +
            Real.exp (-lam₁ * t) • (v₀ - v₁)‖ := by rw [hsplit]
      _ ≤ ‖cauchySolution A₀ (v₁ - v₀) t + (Real.exp (-lam₀ j * t) - Real.exp (-lam₁ * t)) • v₀‖ +
            ‖Real.exp (-lam₁ * t) • (v₀ - v₁)‖ := norm_add_le _ _
      _ ≤ ‖cauchySolution A₀ (v₁ - v₀) t‖ +
            ‖(Real.exp (-lam₀ j * t) - Real.exp (-lam₁ * t)) • v₀‖ +
            ‖Real.exp (-lam₁ * t) • (v₀ - v₁)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ Real.exp (-lam₀_pos * t) * Ψ_w + t * Real.exp (-(min lam₀_pos γ_pos) * t) * Ψ_γ +
            Real.exp (-γ_pos * t) * Ψ_w := by gcongr
      _ = (Real.exp (-lam₀_pos * t) + Real.exp (-γ_pos * t)) * Ψ_w +
            t * Real.exp (-(min lam₀_pos γ_pos) * t) * Ψ_γ := by ring

/-- Unconditional Frobenius-norm Duhamel contraction bound for positive-semidefinite matrices:
`‖cauchySolution M₀ u₀ t - cauchySolution M₁ u₀ t‖ ≤ t * ‖M₁ - M₀‖ * ‖u₀‖` for all `t ≥ 0`,
valid with arbitrary repeated eigenvalues and arbitrary perturbation norm. -/
theorem norm_cauchySolution_sub_le_duhamel {n : Type*} [Fintype n] [DecidableEq n]
    {M₀ M₁ : Matrix n n ℝ} (hM₀ : M₀.PosSemidef) (hM₁ : M₁.PosSemidef)
    (u₀ : EuclideanSpace ℝ n) {t : ℝ} (ht : 0 ≤ t) :
    ‖cauchySolution M₀ u₀ t - cauchySolution M₁ u₀ t‖ ≤ t * ‖M₁ - M₀‖ * ‖u₀‖ := by
  let g : ℝ → EuclideanSpace ℝ n := fun s ↦
    WithLp.toLp 2 ((NormedSpace.exp ((s - t) • M₀) * NormedSpace.exp ((-s) • M₁)) *ᵥ u₀.ofLp)
  let g' : ℝ → EuclideanSpace ℝ n := fun s ↦
    cauchySolution M₀ (WithLp.toLp 2 ((M₀ - M₁) *ᵥ (cauchySolution M₁ u₀ s).ofLp)) (t - s)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ by
    have hE₀ := (hasDerivAt_exp_smul_const M₀ (s - t)).scomp s ((hasDerivAt_id' s).sub_const t)
    have hE₁ := (hasDerivAt_exp_smul_const' M₁ (-s)).scomp s (hasDerivAt_neg s)
    refine ((isBoundedLinearMap_toLp_mulVec u₀.ofLp).hasFDerivAt.comp_hasDerivAt s
      (hE₀.mul hE₁)).congr_deriv ?_
    ext i
    have hmat : ((1 : ℝ) • (NormedSpace.exp ((s - t) • M₀) * M₀)) * NormedSpace.exp ((-s) • M₁) +
          NormedSpace.exp ((s - t) • M₀) * ((-1 : ℝ) • (M₁ * NormedSpace.exp ((-s) • M₁))) =
        NormedSpace.exp (-(t - s) • M₀) * ((M₀ - M₁) * NormedSpace.exp ((-s) • M₁)) := by
      rw [show s - t = -(t - s) by ring, one_smul, neg_one_smul, Matrix.mul_neg,
        ← sub_eq_add_neg, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    change ((((1 : ℝ) • (NormedSpace.exp ((s - t) • M₀) * M₀)) * NormedSpace.exp ((-s) • M₁) +
      NormedSpace.exp ((s - t) • M₀) * ((-1 : ℝ) • (M₁ * NormedSpace.exp ((-s) • M₁)))) *ᵥ
        u₀.ofLp) i = (g' s).ofLp i
    rw [hmat]; simp [g', cauchySolution, Matrix.mulVec_mulVec]
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖g' s‖ ≤ ‖M₁ - M₀‖ * ‖u₀‖ := fun s hs ↦ by
    calc ‖g' s‖ ≤ ‖WithLp.toLp 2 ((M₀ - M₁) *ᵥ (cauchySolution M₁ u₀ s).ofLp)‖ :=
          norm_cauchySolution_le_of_posSemidef hM₀ _ (sub_nonneg.mpr hs.2)
      _ ≤ ‖M₀ - M₁‖ * ‖cauchySolution M₁ u₀ s‖ := norm_toLp_mulVec_le_frobenius_norm _ _
      _ ≤ ‖M₀ - M₁‖ * ‖u₀‖ :=
          mul_le_mul_of_nonneg_left (norm_cauchySolution_le_of_posSemidef hM₁ u₀ hs.1)
            (norm_nonneg _)
      _ = ‖M₁ - M₀‖ * ‖u₀‖ := by rw [norm_sub_rev]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hg_deriv s).hasDerivWithinAt) hbound (convex_Icc 0 t)
    (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
  have hg0 : g 0 = cauchySolution M₀ u₀ t := by
    ext i; simp [g, cauchySolution, NormedSpace.exp_zero]
  have hgt : g t = cauchySolution M₁ u₀ t := by
    ext i; simp [g, cauchySolution, NormedSpace.exp_zero]
  rw [hg0, hgt, norm_sub_rev, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at hmvt
  linarith

end Papers.arxiv_2412_20591
