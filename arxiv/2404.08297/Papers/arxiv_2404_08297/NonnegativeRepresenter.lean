module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brayan M. Shali, Henk J. van Waarde,
   "Towards a representer theorem for identification of passive systems", arXiv:2404.08297 (v1),
   https://arxiv.org/abs/2404.08297. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Analysis.InnerProductSpace.Modulus
public import Papers.arxiv_2404_08297.RKHS

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Topology.Order.Compact

/-!
# Representer Theorem for Nonnegative Input-Output Operators

This module formalizes the sum-of-squares operator parametrization, orthogonal-projection
reduction, finite-dimensional representer theorem, unconditional coercive attainment, and
kernel-Gram-square-root reformulation for regularized identification of nonnegative input-output
operators, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_08297.scalarDivFactor`,
  `Papers.arxiv_2404_08297.isNonnegOp_real_iff`,
  `Papers.arxiv_2404_08297.apply_zero_of_continuous_of_isNonnegOp`,
  `Papers.arxiv_2404_08297.continuous_scalarDivFactor`,
  `Papers.arxiv_2404_08297.scalarDivFactor_nonneg`,
  `Papers.arxiv_2404_08297.isNonnegOp_scalar_sos`: scalar difference-quotient factorization
  `f x = g x * x` for continuous real operators differentiable at zero and scalar sum-of-squares
  models `x ↦ ⟪φ₀ x, Q (φ₀ x)⟫_ℝ * x`.
* `Papers.arxiv_2404_08297.sosInputOutputOp`,
  `Papers.arxiv_2404_08297.operatorMisfit`,
  `Papers.arxiv_2404_08297.nonnegRegCost`: sum-of-squares input-output operators
  `G u = (ϕ u)* Q (ϕ u u)`, empirical misfit `L(Q)`, and operator-norm regularized cost
  `L(Q) + γ ‖Q‖` over `nonnegCLMSet W`.
* `Papers.arxiv_2404_08297.sampleRowOp`,
  `Papers.arxiv_2404_08297.featureSampleSubspace`,
  `Papers.arxiv_2404_08297.featureSampleProj`,
  `Papers.arxiv_2404_08297.projection_nonnegativity`,
  `Papers.arxiv_2404_08297.projectedNonnegSet`,
  `Papers.arxiv_2404_08297.sInf_nonnegRegCost_eq_sInf_projectedNonnegSet`: sample row operator
  `Φ`, finite-dimensional sample feature subspace `Ŵ = ∑ i, im (ϕ (u i))`, orthogonal projection
  `Π`, invariance of `L`, contraction of operator norm, preservation of `nonnegCLMSet W`, and
  infimum reduction to `Q̂`.
* `Papers.arxiv_2404_08297.exists_isSelfAdjoint_featureSampleProj_eq`,
  `Papers.arxiv_2404_08297.projectedNonnegSet_eq_image_nonnegCLMSet`,
  `Papers.arxiv_2404_08297.reducedNonnegCost`,
  `Papers.arxiv_2404_08297.exists_isMinOn_nonnegRegCost_iff_reducedNonnegCost`,
  `Papers.arxiv_2404_08297.isMinOn_nonnegRegCost_sampleRowOp_conj`,
  `Papers.arxiv_2404_08297.sampleRowOp_comp_comp_adjoint_eq_sum_blockEntries`,
  `Papers.arxiv_2404_08297.exists_isMinOn_nonnegRegCost`,
  `Papers.arxiv_2404_08297.exists_isMinOn_reducedNonnegCost`: self-adjoint factorization
  `Π = Φ N Φ*`, finite-dimensional parametrization `Q̂ = {Φ M Φ* | M ∈ ℬ⁺(Uⁿ)}`, equivalence of
  minimizer existence, representer theorem `Q̂ = Φ M Φ* = ∑ i, ∑ j, ϕ(u_i) M_{ij} ϕ(u_j)*`, and
  unconditional coercive attainment for `0 < γ` when `U` is finite-dimensional.
* `Papers.arxiv_2404_08297.kernelColOp`,
  `Papers.arxiv_2404_08297.kernelInputOutputOp`,
  `Papers.arxiv_2404_08297.gramSqrt`,
  `Papers.arxiv_2404_08297.opNorm_sampleRowOp_conj_eq_opNorm_gramSqrt_conj`,
  `Papers.arxiv_2404_08297.kernelNonnegCost`,
  `Papers.arxiv_2404_08297.kernelNonnegCostUnscaled`,
  `Papers.arxiv_2404_08297.isMinOn_nonnegRegCost_and_eq_kernelInputOutputOp`,
  `Papers.arxiv_2404_08297.exists_minimizer_kernelNonnegCostUnscaled_not_minimizer_nonnegRegCost`:
  kernel column operators `κ(v)`, kernel-only evaluation `G v = κ(v)* M κ(v) v`, positive Gram
  square root `K^{1/2}`, general Hilbert-space norm identity `‖Φ M Φ*‖ = ‖K^{1/2} M K^{1/2}‖`,
  repaired kernel representer corollary, and counterexample to the literal unscaled corollary.

## Source correspondence

* Section V, Example 1 (`ex:approach`, lines 323–336, equations (25)–(26) / `eq:f_form`):
  `scalarDivFactor`, `isNonnegOp_real_iff`, `apply_zero_of_continuous_of_isNonnegOp`,
  `mul_scalarDivFactor_eq`, `continuous_scalarDivFactor`, `scalarDivFactor_nonneg`,
  `isNonnegOp_mul_id_of_nonneg`, `continuous_and_differentiableAt_zero_and_isNonnegOp_iff`,
  `isNonnegOp_scalar_sos`, `isNonnegOp_scalar_vecToCLM_sos`.
* Section V, sum-of-squares operators and regularized cost (lines 339–356, equations (27)–(29) /
  `eq:G`, `eq:min_re`): `sosInputOutputOp`, `inner_sosInputOutputOp`,
  `isNonnegOp_sosInputOutputOp`, `operatorMisfit`, `nonnegRegCost`.
* Section V, sample feature subspace and Lemma 1 (`lem:projection_nonnegativity`, lines 359–395,
  equations (30)–(33) / `eq:min_hatQ`): `sampleRowOp`, `featureSampleSubspace`,
  `featureSampleSubspace_eq_range_sampleRowOp`, `instFiniteDimensionalFeatureSampleSubspace`,
  `featureSampleProj`, `operatorMisfit_proj_conj`, `opNorm_proj_conj_le`,
  `proj_conj_mem_nonnegCLMSet`, `projection_nonnegativity`, `projectedNonnegSet`,
  `sInf_nonnegRegCost_eq_sInf_projectedNonnegSet`.
* Section V, Lemma 2 (`lem:projection_form`), Lemma 3 (`lem:Q_form`), and Theorem 1
  (`thm:representer`, lines 397–461, equations (34)–(42) / `eq:min_M`, `eq:Q_representer_compact`,
  `eq:Q_representer`): `exists_isSelfAdjoint_featureSampleProj_eq`,
  `projectedNonnegSet_eq_image_nonnegCLMSet`, `reducedNonnegCost`,
  `exists_isMinOn_nonnegRegCost_iff_reducedNonnegCost`, `isMinOn_nonnegRegCost_sampleRowOp_conj`,
  `sampleRowOp_comp_comp_adjoint_eq_sum_blockEntries`, `exists_isMinOn_nonnegRegCost`,
  `exists_isMinOn_reducedNonnegCost`.
* Section V, kernel evaluation, Gram square root, Lemma 4, and Corollary 1 (`cor:representer`,
  lines 463–521, equations (43)–(52) / `eq:G_M`, `eq:Ku`, `eq:cost_kernel`, `eq:PhiMPhi_norm`,
  `eq:min_M_re`): `kernelColOp`, `kernelColOp_featureKernel_eq`, `kernelInputOutputOp`,
  `sosInputOutputOp_representer_eq_kernelInputOutputOp`, `operatorMisfit_sampleRowOp_conj_eq`,
  `gramOp_eq_rowCLM_kernelColOp`, `gramSqrt`, `gramSqrt_comp_self`,
  `opNorm_sampleRowOp_conj_eq_opNorm_gramSqrt_conj`, `kernelNonnegCost`,
  `kernelNonnegCostUnscaled`, `reducedNonnegCost_eq_kernelNonnegCost`,
  `exists_isMinOn_nonnegRegCost_iff_kernelNonnegCost`,
  `isMinOn_nonnegRegCost_and_eq_kernelInputOutputOp`.

## Formalization Notes

* In Section V (`arXiv:2404.08297v1`, Corollary 1 / `cor:representer`, equation (52) /
  `eq:min_M_re`, lines 513–520), the regularization weight `γ > 0` from equations (29) and (36) is
  omitted before `‖K^{1/2} M K^{1/2}‖` (whereas Section VI restores `γ` in `∑ p_i + γ p_0`). On
  `U = W = EuclideanSpace ℝ (Fin 1)` with identity feature map, `u₀ = e₀`, `y₀ = 2 • e₀`, and
  `γ = 10`, the unscaled objective `kernelNonnegCostUnscaled` has unique global minimizer
  `M₁ = (3 / 2) • 1` on `nonnegCLMSet (SignalTuple 1 U)`, yet `Q̂ = Φ M₁ Φ*` has cost `61 / 4 > 4`
  for `nonnegRegCost ϕ u y 10` (strictly larger than the cost `4` at `0`), as proved in
  `exists_minimizer_kernelNonnegCostUnscaled_not_minimizer_nonnegRegCost`. Both the literal
  unscaled objective `kernelNonnegCostUnscaled` and the `γ`-weighted objective `kernelNonnegCost`
  (with the repaired Corollary 1) are formalized below.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2404_08297

/-! ### Scalar motivating example: difference-quotient factorization and sum of squares -/

section ScalarExample

/-- Difference-quotient factor `g(x)` associated with a scalar function `f : ℝ → ℝ`, equal to
`deriv f 0` at `x = 0` and `f x / x` for `x ≠ 0`. -/
def scalarDivFactor (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x = 0 then deriv f 0 else f x / x

theorem scalarDivFactor_def (f : ℝ → ℝ) (x : ℝ) :
    scalarDivFactor f x = if x = 0 then deriv f 0 else f x / x := by rfl

theorem scalarDivFactor_apply (f : ℝ → ℝ) (x : ℝ) :
    scalarDivFactor f x = if x = 0 then deriv f 0 else f x / x := by rfl

@[simp, grind =]
theorem scalarDivFactor_zero (f : ℝ → ℝ) :
    scalarDivFactor f 0 = deriv f 0 := by simp [scalarDivFactor_def]

theorem scalarDivFactor_of_ne_zero (f : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    scalarDivFactor f x = f x / x := by
  rw [scalarDivFactor_def]
  split_ifs with h
  · exact absurd h hx
  · rfl

/-- Viewed as an operator `ℝ → ℝ`, a function `f` is nonnegative if and only if `0 ≤ f x * x` for
all `x : ℝ`. -/
theorem isNonnegOp_real_iff {f : ℝ → ℝ} :
    IsNonnegOp f ↔ ∀ x : ℝ, 0 ≤ f x * x := by
  rw [isNonnegOp_iff]
  refine forall_congr' fun x ↦ ?_
  rw [Real.inner_apply, mul_comm]

/-- Every continuous nonnegative scalar operator `f : ℝ → ℝ` vanishes at `0`. -/
theorem apply_zero_of_continuous_of_isNonnegOp {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_nonneg : IsNonnegOp f) :
    f 0 = 0 := by
  have hmul := isNonnegOp_real_iff.mp hf_nonneg
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := 0))
      (-f 0) (neg_pos.mpr hlt)
    have hx_pos : 0 < δ / 2 := half_pos hδ_pos
    have hx_dist : dist (δ / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
      linarith
    have hfx_dist := hδ hx_dist
    rw [Real.dist_eq, abs_lt] at hfx_dist
    have hfx_neg : f (δ / 2) < 0 := by linarith [hfx_dist.2]
    exact (mul_neg_of_neg_of_pos hfx_neg hx_pos).not_ge (hmul (δ / 2))
  · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := 0))
      (f 0) hgt
    have hx_neg : -(δ / 2) < 0 := neg_lt_zero.mpr (half_pos hδ_pos)
    have hx_dist : dist (-(δ / 2)) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_neg hx_neg, neg_neg]
      linarith
    have hfx_dist := hδ hx_dist
    rw [Real.dist_eq, abs_lt] at hfx_dist
    have hfx_pos : 0 < f (-(δ / 2)) := by linarith [hfx_dist.1]
    exact (mul_neg_of_pos_of_neg hfx_pos hx_neg).not_ge (hmul (-(δ / 2)))

/-- Whenever `f 0 = 0`, `scalarDivFactor f` agrees everywhere with `dslope f 0`. -/
private theorem scalarDivFactor_eq_dslope {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    scalarDivFactor f = dslope f 0 := by
  funext x
  by_cases hx : x = 0
  · subst hx; rw [scalarDivFactor_zero, dslope_same]
  · rw [scalarDivFactor_of_ne_zero f hx, dslope_of_ne f hx, slope_def_field, hf0, sub_zero,
      sub_zero]

/-- If `f 0 = 0`, then `f` factors everywhere as `f x = scalarDivFactor f x * x`. -/
theorem mul_scalarDivFactor_eq_of_apply_zero {f : ℝ → ℝ} (hf0 : f 0 = 0) (x : ℝ) :
    scalarDivFactor f x * x = f x := by
  by_cases hx : x = 0
  · subst hx; rw [mul_zero, hf0]
  · rw [scalarDivFactor_of_ne_zero f hx, div_mul_cancel₀ _ hx]

/-- For a continuous nonnegative operator `f : ℝ → ℝ`, `scalarDivFactor f x * x = f x` holds for
all `x : ℝ`. -/
theorem mul_scalarDivFactor_eq {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_nonneg : IsNonnegOp f) (x : ℝ) :
    scalarDivFactor f x * x = f x :=
  mul_scalarDivFactor_eq_of_apply_zero
    (apply_zero_of_continuous_of_isNonnegOp hf_cont hf_nonneg) x

/-- If `f : ℝ → ℝ` is continuous, differentiable at `0`, and satisfies `f 0 = 0`, then
`scalarDivFactor f` is continuous on `ℝ`. -/
theorem continuous_scalarDivFactor_of_apply_zero {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_diff : DifferentiableAt ℝ f 0) (hf0 : f 0 = 0) :
    Continuous (scalarDivFactor f) := by
  rw [scalarDivFactor_eq_dslope hf0, ← continuousOn_univ, continuousOn_dslope Filter.univ_mem]
  exact ⟨hf_cont.continuousOn, hf_diff⟩

/-- If `f : ℝ → ℝ` is continuous, differentiable at `0`, and nonnegative as an operator, then
`scalarDivFactor f` is continuous on `ℝ`. -/
theorem continuous_scalarDivFactor {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_diff : DifferentiableAt ℝ f 0) (hf_nonneg : IsNonnegOp f) :
    Continuous (scalarDivFactor f) :=
  continuous_scalarDivFactor_of_apply_zero hf_cont hf_diff
    (apply_zero_of_continuous_of_isNonnegOp hf_cont hf_nonneg)

/-- If `f : ℝ → ℝ` is continuous, differentiable at `0`, and nonnegative as an operator, then
`0 ≤ scalarDivFactor f x` for every `x : ℝ`. -/
theorem scalarDivFactor_nonneg {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_diff : DifferentiableAt ℝ f 0) (hf_nonneg : IsNonnegOp f)
    (x : ℝ) :
    0 ≤ scalarDivFactor f x := by
  have hmul := isNonnegOp_real_iff.mp hf_nonneg
  have hne : ∀ y : ℝ, y ≠ 0 → 0 ≤ scalarDivFactor f y := fun y hy ↦ by
    rw [scalarDivFactor_of_ne_zero f hy]
    have hdiv : f y / y = f y * y / y ^ 2 := by field_simp [hy]
    rw [hdiv]
    exact div_nonneg (hmul y) (sq_nonneg y)
  by_cases hx : x = 0
  · subst hx
    have hcont := (continuous_scalarDivFactor hf_cont hf_diff hf_nonneg).continuousAt (x := 0)
    refine ge_of_tendsto
      (tendsto_nhdsWithin_of_tendsto_nhds (s := ({0}ᶜ : Set ℝ)) hcont.tendsto) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hne y hy
  · exact hne x hx

/-- Converse scalar factorization: for any pointwise nonnegative function `g : ℝ → ℝ`, the map
`x ↦ g x * x` is a nonnegative operator on `ℝ`. -/
theorem isNonnegOp_mul_id_of_nonneg {g : ℝ → ℝ} (hg : ∀ x : ℝ, 0 ≤ g x) :
    IsNonnegOp (fun x : ℝ ↦ g x * x) := by
  rw [isNonnegOp_real_iff]
  intro x
  calc 0 ≤ g x * x ^ 2 := mul_nonneg (hg x) (sq_nonneg x)
    _ = g x * x * x := by ring

/-- Full scalar characterization: a continuous function `f : ℝ → ℝ` differentiable at `0` is a
nonnegative operator if and only if `f x = g x * x` for some continuous nonnegative `g : ℝ → ℝ`. -/
theorem continuous_and_differentiableAt_zero_and_isNonnegOp_iff {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_diff : DifferentiableAt ℝ f 0) :
    IsNonnegOp f ↔
      ∃ g : ℝ → ℝ, Continuous g ∧ (∀ x : ℝ, 0 ≤ g x) ∧ ∀ x : ℝ, f x = g x * x := by
  constructor
  · intro hf_nonneg
    exact ⟨scalarDivFactor f, continuous_scalarDivFactor hf_cont hf_diff hf_nonneg,
      scalarDivFactor_nonneg hf_cont hf_diff hf_nonneg,
      fun x ↦ (mul_scalarDivFactor_eq hf_cont hf_nonneg x).symm⟩
  · rintro ⟨g, _, hg_nonneg, hfg⟩
    rw [funext hfg]
    exact isNonnegOp_mul_id_of_nonneg hg_nonneg

/-- Identifying a feature vector `φ₀ x : W` with `vecToCLM (φ₀ x) : ℝ →L[ℝ] W`, the scalar
expression `(vecToCLM (φ₀ x))* Q (vecToCLM (φ₀ x) x)` equals `⟪φ₀ x, Q (φ₀ x)⟫_ℝ * x`. -/
theorem adjoint_vecToCLM_apply_mul_eq {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W]
    (φ₀ : ℝ → W) (Q : W →L[ℝ] W) (x : ℝ) :
    (vecToCLM (φ₀ x)).adjoint (Q (vecToCLM (φ₀ x) x)) = ⟪φ₀ x, Q (φ₀ x)⟫_ℝ * x := by
  rw [vecToCLM_apply, map_smul, adjoint_vecToCLM_apply, real_inner_smul_right, mul_comm]

/-- Scalar sum-of-squares nonnegativity: for any feature map `φ₀ : ℝ → W` into a real Hilbert space
and any `Q ∈ nonnegCLMSet W`, the scalar function `x ↦ ⟪φ₀ x, Q (φ₀ x)⟫_ℝ * x` satisfies
`IsNonnegOp`. -/
theorem isNonnegOp_scalar_sos {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (φ₀ : ℝ → W) {Q : W →L[ℝ] W} (hQ : Q ∈ nonnegCLMSet W) :
    IsNonnegOp (fun x : ℝ ↦ ⟪φ₀ x, Q (φ₀ x)⟫_ℝ * x) :=
  isNonnegOp_mul_id_of_nonneg fun x ↦ (mem_nonnegCLMSet_iff.mp hQ).inner_nonneg_right (φ₀ x)

/-- Vector-as-operator formulation of scalar sum-of-squares nonnegativity: for `φ₀ : ℝ → W` and
`Q ∈ nonnegCLMSet W`, `x ↦ (vecToCLM (φ₀ x)).adjoint (Q (vecToCLM (φ₀ x) x))` satisfies
`IsNonnegOp`. -/
theorem isNonnegOp_scalar_vecToCLM_sos {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W]
    (φ₀ : ℝ → W) {Q : W →L[ℝ] W} (hQ : Q ∈ nonnegCLMSet W) :
    IsNonnegOp (fun x : ℝ ↦ (vecToCLM (φ₀ x)).adjoint (Q (vecToCLM (φ₀ x) x))) := by
  simpa only [adjoint_vecToCLM_apply_mul_eq] using isNonnegOp_scalar_sos φ₀ hQ

end ScalarExample

/-! ### Sum-of-squares input-output operators and operator-norm regularized cost -/

section SumOfSquaresModel

variable {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Nonlinear sum-of-squares input-output operator `G u = (ϕ u)* Q (ϕ u u)` induced by a feature
map `ϕ : U → (U →L[ℝ] W)` and a bounded linear operator `Q : W →L[ℝ] W`. -/
def sosInputOutputOp (ϕ : U → (U →L[ℝ] W)) (Q : W →L[ℝ] W) (u : U) : U :=
  (ϕ u).adjoint (Q (ϕ u u))

theorem sosInputOutputOp_def (ϕ : U → (U →L[ℝ] W)) (Q : W →L[ℝ] W) (u : U) :
    sosInputOutputOp ϕ Q u = (ϕ u).adjoint (Q (ϕ u u)) := by rfl

@[simp, grind =]
theorem sosInputOutputOp_apply (ϕ : U → (U →L[ℝ] W)) (Q : W →L[ℝ] W) (u : U) :
    sosInputOutputOp ϕ Q u = (ϕ u).adjoint (Q (ϕ u u)) := by rfl

/-- Specialization of `sosInputOutputOp` to `U = ℝ` with `ϕ x = vecToCLM (φ₀ x)` recovers the
scalar sum-of-squares form `⟪φ₀ x, Q (φ₀ x)⟫_ℝ * x`. -/
theorem sosInputOutputOp_vecToCLM (φ₀ : ℝ → W) (Q : W →L[ℝ] W) (x : ℝ) :
    sosInputOutputOp (fun t : ℝ ↦ vecToCLM (φ₀ t)) Q x = ⟪φ₀ x, Q (φ₀ x)⟫_ℝ * x :=
  adjoint_vecToCLM_apply_mul_eq φ₀ Q x

/-- Inner-product identity `⟪sosInputOutputOp ϕ Q u, u⟫_ℝ = ⟪Q (ϕ u u), ϕ u u⟫_ℝ`. -/
theorem inner_sosInputOutputOp (ϕ : U → (U →L[ℝ] W)) (Q : W →L[ℝ] W) (u : U) :
    ⟪sosInputOutputOp ϕ Q u, u⟫_ℝ = ⟪Q (ϕ u u), ϕ u u⟫_ℝ := by
  rw [sosInputOutputOp_apply, ContinuousLinearMap.adjoint_inner_left]

/-- Whenever `Q ∈ nonnegCLMSet W`, the induced input-output operator `sosInputOutputOp ϕ Q` is
nonnegative on `U`. -/
theorem isNonnegOp_sosInputOutputOp (ϕ : U → (U →L[ℝ] W)) {Q : W →L[ℝ] W}
    (hQ : Q ∈ nonnegCLMSet W) :
    IsNonnegOp (sosInputOutputOp ϕ Q) :=
  IsNonnegOp.feature_conj ϕ (mem_nonnegCLMSet_iff.mp hQ)

/-- Empirical data misfit `L(Q) = ∑ i, ‖(ϕ (u i))* Q (ϕ (u i) (u i)) - y i‖ ^ 2` viewed as a
functional of the feature-space operator `Q : W →L[ℝ] W`. -/
def operatorMisfit {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U) (Q : W →L[ℝ] W) : ℝ :=
  dataMisfit u y (sosInputOutputOp ϕ Q)

theorem operatorMisfit_def {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U) (Q : W →L[ℝ] W) :
    operatorMisfit ϕ u y Q = dataMisfit u y (sosInputOutputOp ϕ Q) := by rfl

theorem operatorMisfit_apply {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U) (Q : W →L[ℝ] W) :
    operatorMisfit ϕ u y Q =
      ∑ i : Fin n, ‖(ϕ (u i)).adjoint (Q (ϕ (u i) (u i))) - y i‖ ^ 2 := by
  rw [operatorMisfit_def, dataMisfit_apply]; rfl

theorem operatorMisfit_nonneg {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U) (Q : W →L[ℝ] W) :
    0 ≤ operatorMisfit ϕ u y Q :=
  dataMisfit_nonneg u y _

/-- Operator-norm regularized least-squares objective `L(Q) + γ * ‖Q‖` over `Q : W →L[ℝ] W`, where
`‖Q‖` is the operator norm on `W →L[ℝ] W`. -/
def nonnegRegCost {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U) (γ : ℝ)
    (Q : W →L[ℝ] W) : ℝ :=
  operatorMisfit ϕ u y Q + γ * ‖Q‖

theorem nonnegRegCost_def {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U) (γ : ℝ)
    (Q : W →L[ℝ] W) :
    nonnegRegCost ϕ u y γ Q = operatorMisfit ϕ u y Q + γ * ‖Q‖ := by rfl

theorem nonnegRegCost_apply {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U) (γ : ℝ)
    (Q : W →L[ℝ] W) :
    nonnegRegCost ϕ u y γ Q =
      (∑ i : Fin n, ‖(ϕ (u i)).adjoint (Q (ϕ (u i) (u i))) - y i‖ ^ 2) + γ * ‖Q‖ := by
  rw [nonnegRegCost_def, operatorMisfit_apply]

theorem nonnegRegCost_nonneg {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U) {γ : ℝ}
    (hγ : 0 ≤ γ) (Q : W →L[ℝ] W) :
    0 ≤ nonnegRegCost ϕ u y γ Q :=
  add_nonneg (operatorMisfit_nonneg ϕ u y Q) (mul_nonneg hγ (norm_nonneg Q))

end SumOfSquaresModel

/-! ### Sample feature subspace `Ŵ`, orthogonal projection `Π`, and projection invariance -/

section SampleProjection

variable {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Horizontal sample feature operator `Φ = [ϕ(u₀) … ϕ(u_{n-1})] : SignalTuple n U →L[ℝ] W`. -/
def sampleRowOp {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U) : SignalTuple n U →L[ℝ] W :=
  rowCLM (fun i ↦ ϕ (u i))

theorem sampleRowOp_def {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U) :
    sampleRowOp ϕ u = rowCLM (fun i ↦ ϕ (u i)) := by rfl

@[simp, grind =]
theorem sampleRowOp_apply {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U) (v : SignalTuple n U) :
    sampleRowOp ϕ u v = ∑ i : Fin n, ϕ (u i) (v i) := by
  rw [sampleRowOp_def, rowCLM_apply]

@[simp]
theorem sampleRowOp_comp_tupleSingleCLM {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U)
    (i : Fin n) :
    (sampleRowOp ϕ u).comp (tupleSingleCLM n U i) = ϕ (u i) := by
  rw [sampleRowOp_def, rowCLM_comp_tupleSingleCLM]

theorem adjoint_sampleRowOp [CompleteSpace U] [CompleteSpace W] {n : ℕ}
    (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U) :
    (sampleRowOp ϕ u).adjoint = colCLM (fun i ↦ (ϕ (u i)).adjoint) := by
  rw [sampleRowOp_def, adjoint_rowCLM]

@[simp, grind =]
theorem adjoint_sampleRowOp_apply [CompleteSpace U] [CompleteSpace W] {n : ℕ}
    (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U) (w : W) (i : Fin n) :
    (sampleRowOp ϕ u).adjoint w i = (ϕ (u i)).adjoint w := by
  rw [sampleRowOp_def, adjoint_rowCLM_apply]

/-- The sample feature subspace `Ŵ = ∑ i, im (ϕ (u i)) ⊆ W`. -/
def featureSampleSubspace {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U) : Submodule ℝ W :=
  ⨆ i : Fin n, LinearMap.range (ϕ (u i) : U →ₗ[ℝ] W)

theorem featureSampleSubspace_def {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U) :
    featureSampleSubspace ϕ u = ⨆ i : Fin n, LinearMap.range (ϕ (u i) : U →ₗ[ℝ] W) := by rfl

theorem apply_mem_featureSampleSubspace {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U)
    (i : Fin n) (x : U) :
    ϕ (u i) x ∈ featureSampleSubspace ϕ u := by
  rw [featureSampleSubspace_def]
  exact Submodule.mem_iSup_of_mem i ⟨x, rfl⟩

theorem featureSampleSubspace_eq_range_sampleRowOp {n : ℕ} (ϕ : U → (U →L[ℝ] W))
    (u : Fin n → U) :
    featureSampleSubspace ϕ u =
      LinearMap.range (sampleRowOp ϕ u : SignalTuple n U →ₗ[ℝ] W) := by
  rw [featureSampleSubspace_def, sampleRowOp_def, range_rowCLM]

theorem sampleRowOp_apply_mem_featureSampleSubspace {n : ℕ} (ϕ : U → (U →L[ℝ] W))
    (u : Fin n → U) (v : SignalTuple n U) :
    sampleRowOp ϕ u v ∈ featureSampleSubspace ϕ u := by
  rw [featureSampleSubspace_eq_range_sampleRowOp]
  exact ⟨v, rfl⟩

/-- When `U` is finite-dimensional, `featureSampleSubspace ϕ u` is the range of `sampleRowOp ϕ u`
on the finite-dimensional space `SignalTuple n U` and is therefore finite-dimensional. -/
instance instFiniteDimensionalFeatureSampleSubspace [FiniteDimensional ℝ U] {n : ℕ}
    (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U) :
    FiniteDimensional ℝ (featureSampleSubspace ϕ u) := by
  have : FiniteDimensional ℝ (SignalTuple n U) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ U)).symm.toLinearEquiv.finiteDimensional
  rw [featureSampleSubspace_eq_range_sampleRowOp]
  exact LinearMap.finiteDimensional_range (sampleRowOp ϕ u : SignalTuple n U →ₗ[ℝ] W)

section FiniteDimensionalU

variable [FiniteDimensional ℝ U]

/-- Orthogonal projection `Π ∈ ℬ(W)` onto the finite-dimensional sample feature subspace `Ŵ`. -/
def featureSampleProj {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U) : W →L[ℝ] W :=
  (featureSampleSubspace ϕ u).starProjection

theorem featureSampleProj_def {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U) :
    featureSampleProj ϕ u = (featureSampleSubspace ϕ u).starProjection := by rfl

/-- The range of `featureSampleProj ϕ u` equals `featureSampleSubspace ϕ u`. -/
theorem range_featureSampleProj {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U) :
    LinearMap.range (featureSampleProj ϕ u : W →ₗ[ℝ] W) = featureSampleSubspace ϕ u := by
  rw [featureSampleProj_def]
  exact (featureSampleSubspace ϕ u).range_starProjection

theorem featureSampleProj_apply_of_mem {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U) {w : W}
    (hw : w ∈ featureSampleSubspace ϕ u) :
    featureSampleProj ϕ u w = w := by
  rw [featureSampleProj_def]
  exact (featureSampleSubspace ϕ u).starProjection_eq_self_iff.mpr hw

/-- Idempotence `Π ∘L Π = Π` of the orthogonal projection onto `Ŵ`. -/
theorem featureSampleProj_comp_self {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U) :
    (featureSampleProj ϕ u).comp (featureSampleProj ϕ u) = featureSampleProj ϕ u := by
  rw [featureSampleProj_def]
  exact (featureSampleSubspace ϕ u).isIdempotentElem_starProjection

theorem norm_featureSampleProj_le_one {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U) :
    ‖featureSampleProj ϕ u‖ ≤ 1 := by
  rw [featureSampleProj_def]
  exact (featureSampleSubspace ϕ u).starProjection_norm_le

theorem norm_featureSampleProj_apply_le {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U) (w : W) :
    ‖featureSampleProj ϕ u w‖ ≤ ‖w‖ := by
  rw [featureSampleProj_def]
  exact (featureSampleSubspace ϕ u).norm_starProjection_apply_le w

/-- Absorption identity `Π ∘L ϕ (u i) = ϕ (u i)` on every sample input `u i`. -/
@[simp]
theorem featureSampleProj_comp_feature {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U)
    (i : Fin n) :
    (featureSampleProj ϕ u).comp (ϕ (u i)) = ϕ (u i) := by
  ext x
  exact featureSampleProj_apply_of_mem ϕ u (apply_mem_featureSampleSubspace ϕ u i x)

/-- Row-operator absorption identity `Π ∘L Φ = Φ`. -/
@[simp]
theorem featureSampleProj_comp_sampleRowOp {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U) :
    (featureSampleProj ϕ u).comp (sampleRowOp ϕ u) = sampleRowOp ϕ u := by
  ext v
  exact featureSampleProj_apply_of_mem ϕ u (sampleRowOp_apply_mem_featureSampleSubspace ϕ u v)

/-- Conjugating any `Q : W →L[ℝ] W` by `Π` does not increase the operator norm:
`‖Π ∘L Q ∘L Π‖ ≤ ‖Q‖`. -/
theorem opNorm_proj_conj_le {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U) (Q : W →L[ℝ] W) :
    ‖(featureSampleProj ϕ u).comp (Q.comp (featureSampleProj ϕ u))‖ ≤ ‖Q‖ := by
  calc ‖(featureSampleProj ϕ u).comp (Q.comp (featureSampleProj ϕ u))‖
      ≤ ‖featureSampleProj ϕ u‖ * ‖Q.comp (featureSampleProj ϕ u)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖Q‖ * ‖featureSampleProj ϕ u‖) :=
          mul_le_mul (norm_featureSampleProj_le_one ϕ u)
            (ContinuousLinearMap.opNorm_comp_le Q (featureSampleProj ϕ u))
            (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖Q‖ * 1) := by gcongr; exact norm_featureSampleProj_le_one ϕ u
    _ = ‖Q‖ := by ring

/-- The projected nonnegative operator cone
`Q̂ = {Π ∘L Q ∘L Π | Q ∈ nonnegCLMSet W} ⊆ nonnegCLMSet W`. -/
def projectedNonnegSet {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U) : Set (W →L[ℝ] W) :=
  {Qhat : W →L[ℝ] W |
    ∃ Q ∈ nonnegCLMSet W, Qhat = (featureSampleProj ϕ u).comp (Q.comp (featureSampleProj ϕ u))}

theorem projectedNonnegSet_def {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U) :
    projectedNonnegSet ϕ u =
      {Qhat : W →L[ℝ] W |
        ∃ Q ∈ nonnegCLMSet W,
          Qhat = (featureSampleProj ϕ u).comp (Q.comp (featureSampleProj ϕ u))} := by rfl

@[simp, grind =]
theorem mem_projectedNonnegSet_iff {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U)
    {Qhat : W →L[ℝ] W} :
    Qhat ∈ projectedNonnegSet ϕ u ↔
      ∃ Q ∈ nonnegCLMSet W,
        Qhat = (featureSampleProj ϕ u).comp (Q.comp (featureSampleProj ϕ u)) := by rfl

theorem zero_mem_projectedNonnegSet {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U) :
    (0 : W →L[ℝ] W) ∈ projectedNonnegSet ϕ u :=
  ⟨0, zero_mem_nonnegCLMSet, by simp⟩

section CompleteW

variable [CompleteSpace W]

/-- Self-adjointness `IsSelfAdjoint Π` of the orthogonal projection onto `Ŵ`. -/
theorem isSelfAdjoint_featureSampleProj {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U) :
    IsSelfAdjoint (featureSampleProj ϕ u) := by
  rw [featureSampleProj_def]
  exact isSelfAdjoint_starProjection (featureSampleSubspace ϕ u)

@[simp]
theorem adjoint_featureSampleProj {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U) :
    (featureSampleProj ϕ u).adjoint = featureSampleProj ϕ u :=
  (isSelfAdjoint_featureSampleProj ϕ u).adjoint_eq

/-- Adjoint absorption identity `(ϕ (u i))* ∘L Π = (ϕ (u i))*` on every sample input `u i`. -/
@[simp]
theorem adjoint_feature_comp_featureSampleProj {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U)
    (i : Fin n) :
    (ϕ (u i)).adjoint.comp (featureSampleProj ϕ u) = (ϕ (u i)).adjoint := by
  calc (ϕ (u i)).adjoint.comp (featureSampleProj ϕ u)
      = (ϕ (u i)).adjoint.comp (featureSampleProj ϕ u).adjoint := by
          rw [adjoint_featureSampleProj]
    _ = ((featureSampleProj ϕ u).comp (ϕ (u i))).adjoint :=
          (ContinuousLinearMap.adjoint_comp _ _).symm
    _ = (ϕ (u i)).adjoint := by rw [featureSampleProj_comp_feature]

/-- Adjoint row-operator absorption identity `Φ* ∘L Π = Φ*`. -/
@[simp]
theorem adjoint_sampleRowOp_comp_featureSampleProj {n : ℕ} (ϕ : U → (U →L[ℝ] W))
    (u : Fin n → U) :
    (sampleRowOp ϕ u).adjoint.comp (featureSampleProj ϕ u) = (sampleRowOp ϕ u).adjoint := by
  calc (sampleRowOp ϕ u).adjoint.comp (featureSampleProj ϕ u)
      = (sampleRowOp ϕ u).adjoint.comp (featureSampleProj ϕ u).adjoint := by
          rw [adjoint_featureSampleProj]
    _ = ((featureSampleProj ϕ u).comp (sampleRowOp ϕ u)).adjoint :=
          (ContinuousLinearMap.adjoint_comp _ _).symm
    _ = (sampleRowOp ϕ u).adjoint := by rw [featureSampleProj_comp_sampleRowOp]

/-- Conjugating any `Q : W →L[ℝ] W` by `Π` leaves the empirical data misfit `L` unchanged:
`operatorMisfit ϕ u y (Π ∘L Q ∘L Π) = operatorMisfit ϕ u y Q`. -/
theorem operatorMisfit_proj_conj {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U)
    (Q : W →L[ℝ] W) :
    operatorMisfit ϕ u y ((featureSampleProj ϕ u).comp (Q.comp (featureSampleProj ϕ u))) =
      operatorMisfit ϕ u y Q := by
  rw [operatorMisfit_def, operatorMisfit_def]
  refine dataMisfit_congr fun i ↦ ?_
  have h1 : featureSampleProj ϕ u (ϕ (u i) (u i)) = ϕ (u i) (u i) :=
    DFunLike.congr_fun (featureSampleProj_comp_feature ϕ u i) (u i)
  have h2 : ∀ z : W, (ϕ (u i)).adjoint (featureSampleProj ϕ u z) = (ϕ (u i)).adjoint z :=
    DFunLike.congr_fun (adjoint_feature_comp_featureSampleProj ϕ u i)
  simp only [sosInputOutputOp_apply, ContinuousLinearMap.comp_apply, h1, h2]

/-- Inner-product identity `⟪(Π ∘L Q ∘L Π) w, w⟫_ℝ = ⟪Q (Π w), Π w⟫_ℝ`. -/
theorem inner_proj_conj {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U)
    (Q : W →L[ℝ] W) (w : W) :
    ⟪(featureSampleProj ϕ u).comp (Q.comp (featureSampleProj ϕ u)) w, w⟫_ℝ =
      ⟪Q (featureSampleProj ϕ u w), featureSampleProj ϕ u w⟫_ℝ := by
  nth_rw 1 [← adjoint_featureSampleProj ϕ u]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left]

/-- Conjugating any nonnegative operator `Q ∈ nonnegCLMSet W` by `Π` preserves membership in
`nonnegCLMSet W`. -/
theorem proj_conj_mem_nonnegCLMSet {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U)
    {Q : W →L[ℝ] W} (hQ : Q ∈ nonnegCLMSet W) :
    (featureSampleProj ϕ u).comp (Q.comp (featureSampleProj ϕ u)) ∈ nonnegCLMSet W := by
  nth_rw 1 [← adjoint_featureSampleProj ϕ u]
  exact adjoint_conj_mem_nonnegCLMSet (featureSampleProj ϕ u) hQ

/-- Combined projection properties: conjugation by `Π` preserves `operatorMisfit`, contracts the
operator norm, and maps `nonnegCLMSet W` into itself. -/
theorem projection_nonnegativity {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U) :
    (∀ Q : W →L[ℝ] W,
      operatorMisfit ϕ u y ((featureSampleProj ϕ u).comp (Q.comp (featureSampleProj ϕ u))) =
        operatorMisfit ϕ u y Q) ∧
    (∀ Q : W →L[ℝ] W,
      ‖(featureSampleProj ϕ u).comp (Q.comp (featureSampleProj ϕ u))‖ ≤ ‖Q‖) ∧
    (∀ Q ∈ nonnegCLMSet W,
      (featureSampleProj ϕ u).comp (Q.comp (featureSampleProj ϕ u)) ∈ nonnegCLMSet W) :=
  ⟨operatorMisfit_proj_conj ϕ u y, opNorm_proj_conj_le ϕ u,
    fun _ hQ ↦ proj_conj_mem_nonnegCLMSet ϕ u hQ⟩

/-- For `0 ≤ γ`, replacing `Q` by `Π ∘L Q ∘L Π` never increases `nonnegRegCost ϕ u y γ`. -/
theorem nonnegRegCost_proj_conj_le {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U)
    {γ : ℝ} (hγ : 0 ≤ γ) (Q : W →L[ℝ] W) :
    nonnegRegCost ϕ u y γ ((featureSampleProj ϕ u).comp (Q.comp (featureSampleProj ϕ u))) ≤
      nonnegRegCost ϕ u y γ Q := by
  rw [nonnegRegCost_def, nonnegRegCost_def, operatorMisfit_proj_conj]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (opNorm_proj_conj_le ϕ u Q) hγ) _

theorem projectedNonnegSet_subset_nonnegCLMSet {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U) :
    projectedNonnegSet ϕ u ⊆ nonnegCLMSet W := by
  rintro _ ⟨Q, hQ, rfl⟩
  exact proj_conj_mem_nonnegCLMSet ϕ u hQ

/-- Infimum reduction from `nonnegCLMSet W` to `projectedNonnegSet ϕ u`: for `0 ≤ γ`,
`sInf (nonnegRegCost ϕ u y γ '' nonnegCLMSet W) =
  sInf (nonnegRegCost ϕ u y γ '' projectedNonnegSet ϕ u)`. -/
theorem sInf_nonnegRegCost_eq_sInf_projectedNonnegSet {n : ℕ} (ϕ : U → (U →L[ℝ] W))
    (u y : Fin n → U) {γ : ℝ} (hγ : 0 ≤ γ) :
    sInf (nonnegRegCost ϕ u y γ '' nonnegCLMSet W) =
      sInf (nonnegRegCost ϕ u y γ '' projectedNonnegSet ϕ u) := by
  have hne_proj : (nonnegRegCost ϕ u y γ '' projectedNonnegSet ϕ u).Nonempty :=
    ⟨nonnegRegCost ϕ u y γ 0, 0, zero_mem_projectedNonnegSet ϕ u, rfl⟩
  have hne_full : (nonnegRegCost ϕ u y γ '' nonnegCLMSet W).Nonempty :=
    ⟨nonnegRegCost ϕ u y γ 0, 0, zero_mem_nonnegCLMSet, rfl⟩
  have hbdd_full : BddBelow (nonnegRegCost ϕ u y γ '' nonnegCLMSet W) :=
    ⟨0, by rintro _ ⟨Q, _, rfl⟩; exact nonnegRegCost_nonneg ϕ u y hγ Q⟩
  have hbdd_proj : BddBelow (nonnegRegCost ϕ u y γ '' projectedNonnegSet ϕ u) :=
    hbdd_full.mono (Set.image_mono (projectedNonnegSet_subset_nonnegCLMSet ϕ u))
  refine le_antisymm
    (csInf_le_csInf hbdd_full hne_proj
      (Set.image_mono (projectedNonnegSet_subset_nonnegCLMSet ϕ u))) ?_
  refine le_csInf hne_full ?_
  rintro _ ⟨Q, hQ, rfl⟩
  refine (csInf_le hbdd_proj ⟨(featureSampleProj ϕ u).comp (Q.comp (featureSampleProj ϕ u)),
    ⟨Q, hQ, rfl⟩, rfl⟩).trans ?_
  exact nonnegRegCost_proj_conj_le ϕ u y hγ Q

end CompleteW

end FiniteDimensionalU

end SampleProjection

/-! ### Self-adjoint projection factorization, finite cone parametrization, and Theorem 1 -/

section RepresenterNonneg

section GeneralU

variable {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Reduced regularized objective `L(Φ M Φ*) + γ * ‖Φ M Φ*‖` over bounded operators
`M : SignalTuple n U →L[ℝ] SignalTuple n U`. -/
def reducedNonnegCost {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U) (γ : ℝ)
    (M : SignalTuple n U →L[ℝ] SignalTuple n U) : ℝ :=
  nonnegRegCost ϕ u y γ ((sampleRowOp ϕ u).comp (M.comp (sampleRowOp ϕ u).adjoint))

theorem reducedNonnegCost_def {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U) (γ : ℝ)
    (M : SignalTuple n U →L[ℝ] SignalTuple n U) :
    reducedNonnegCost ϕ u y γ M =
      nonnegRegCost ϕ u y γ ((sampleRowOp ϕ u).comp (M.comp (sampleRowOp ϕ u).adjoint)) := by rfl

theorem reducedNonnegCost_apply {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U) (γ : ℝ)
    (M : SignalTuple n U →L[ℝ] SignalTuple n U) :
    reducedNonnegCost ϕ u y γ M =
      operatorMisfit ϕ u y ((sampleRowOp ϕ u).comp (M.comp (sampleRowOp ϕ u).adjoint)) +
        γ * ‖(sampleRowOp ϕ u).comp (M.comp (sampleRowOp ϕ u).adjoint)‖ := by rfl

/-- Sum-of-blocks expansion of `Φ M Φ*`: for any `M : SignalTuple n U →L[ℝ] SignalTuple n U`,
`Φ M Φ* = ∑ i, ∑ j, ϕ(u_i) M_{ij} ϕ(u_j)*`. -/
theorem sampleRowOp_comp_comp_adjoint_eq_sum_blockEntries {n : ℕ}
    (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U)
    (M : SignalTuple n U →L[ℝ] SignalTuple n U) :
    (sampleRowOp ϕ u).comp (M.comp (sampleRowOp ϕ u).adjoint) =
      ∑ i : Fin n, ∑ j : Fin n, (ϕ (u i)).comp ((blockEntries M i j).comp (ϕ (u j)).adjoint) := by
  rw [sampleRowOp_def, rowCLM_comp_blockCLM_comp_adjoint]

end GeneralU

section FiniteDimensionalRepresenter

variable {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Orthogonal projection factorization: when `U` is finite-dimensional, there exists a
self-adjoint operator `N : SignalTuple n U →L[ℝ] SignalTuple n U` such that `Π = Φ N Φ*`. -/
theorem exists_isSelfAdjoint_featureSampleProj_eq {n : ℕ}
    (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U) :
    ∃ N : SignalTuple n U →L[ℝ] SignalTuple n U,
      IsSelfAdjoint N ∧
        featureSampleProj ϕ u = (sampleRowOp ϕ u).comp (N.comp (sampleRowOp ϕ u).adjoint) := by
  let b := stdOrthonormalBasis ℝ (featureSampleSubspace ϕ u)
  have hmem : ∀ k : Fin (Module.finrank ℝ (featureSampleSubspace ϕ u)),
      ∃ v : SignalTuple n U, sampleRowOp ϕ u v = (b k : W) := fun k ↦ by
    have hbk : (b k : W) ∈ LinearMap.range (sampleRowOp ϕ u : SignalTuple n U →ₗ[ℝ] W) := by
      rw [← featureSampleSubspace_eq_range_sampleRowOp]
      exact (b k).2
    exact hbk
  choose v hv using hmem
  let N : SignalTuple n U →L[ℝ] SignalTuple n U :=
    ∑ k : Fin (Module.finrank ℝ (featureSampleSubspace ϕ u)), outerCLM (v k) (v k)
  refine ⟨N, ?_, ?_⟩
  · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ adjoint_outerCLM (v k) (v k)
  · have hProj : featureSampleProj ϕ u =
        ∑ k : Fin (Module.finrank ℝ (featureSampleSubspace ϕ u)),
          outerCLM (b k : W) (b k : W) := by
      rw [featureSampleProj_def, b.starProjection_eq_sum_rankOne]
      exact Finset.sum_congr rfl fun k _ ↦ (outerCLM_eq_rankOne (b k : W) (b k : W)).symm
    rw [hProj]
    ext w
    simp only [N, ContinuousLinearMap.comp_apply, sum_apply, map_sum, outerCLM_apply,
      ContinuousLinearMap.adjoint_inner_right, map_smul, hv]

/-- Finite-dimensional cone parametrization:
`projectedNonnegSet ϕ u = {Φ M Φ* | M ∈ nonnegCLMSet (SignalTuple n U)}`. -/
theorem projectedNonnegSet_eq_image_nonnegCLMSet {n : ℕ}
    (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U) :
    projectedNonnegSet ϕ u =
      (fun M : SignalTuple n U →L[ℝ] SignalTuple n U ↦
        (sampleRowOp ϕ u).comp (M.comp (sampleRowOp ϕ u).adjoint)) ''
          nonnegCLMSet (SignalTuple n U) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨Q, hQ, rfl⟩
    obtain ⟨N, hN_sa, hProj⟩ := exists_isSelfAdjoint_featureSampleProj_eq ϕ u
    have hN_adj : N.adjoint = N := hN_sa.adjoint_eq
    let A : SignalTuple n U →L[ℝ] W := (sampleRowOp ϕ u).comp N
    let M : SignalTuple n U →L[ℝ] SignalTuple n U := A.adjoint.comp (Q.comp A)
    refine ⟨M, adjoint_conj_mem_nonnegCLMSet A hQ, ?_⟩
    have hA_adj : A.adjoint = N.comp (sampleRowOp ϕ u).adjoint := by
      change ((sampleRowOp ϕ u).comp N).adjoint = N.comp (sampleRowOp ϕ u).adjoint
      rw [ContinuousLinearMap.adjoint_comp, hN_adj]
    change (sampleRowOp ϕ u).comp ((A.adjoint.comp (Q.comp A)).comp (sampleRowOp ϕ u).adjoint) =
      (featureSampleProj ϕ u).comp (Q.comp (featureSampleProj ϕ u))
    rw [hA_adj, hProj]
    ext w; simp [A]
  · rintro _ ⟨M, hM, rfl⟩
    let Qhat : W →L[ℝ] W := (sampleRowOp ϕ u).comp (M.comp (sampleRowOp ϕ u).adjoint)
    refine ⟨Qhat, conj_adjoint_mem_nonnegCLMSet (sampleRowOp ϕ u) hM, ?_⟩
    change Qhat = (featureSampleProj ϕ u).comp (Qhat.comp (featureSampleProj ϕ u))
    have h1 : (featureSampleProj ϕ u).comp Qhat = Qhat := by
      change (featureSampleProj ϕ u).comp
        ((sampleRowOp ϕ u).comp (M.comp (sampleRowOp ϕ u).adjoint)) = Qhat
      rw [← ContinuousLinearMap.comp_assoc, featureSampleProj_comp_sampleRowOp]
    rw [← ContinuousLinearMap.comp_assoc, h1]
    change Qhat = ((sampleRowOp ϕ u).comp M).comp
      ((sampleRowOp ϕ u).adjoint.comp (featureSampleProj ϕ u))
    rw [adjoint_sampleRowOp_comp_featureSampleProj, ContinuousLinearMap.comp_assoc]

/-- If `M ∈ nonnegCLMSet (SignalTuple n U)` minimizes `reducedNonnegCost ϕ u y γ` on
`nonnegCLMSet (SignalTuple n U)` for `0 ≤ γ`, then `Q̂ = Φ M Φ*` belongs to `nonnegCLMSet W` and
minimizes `nonnegRegCost ϕ u y γ` on `nonnegCLMSet W`. -/
theorem isMinOn_nonnegRegCost_sampleRowOp_conj_of_nonneg {n : ℕ}
    (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U) {γ : ℝ} (hγ : 0 ≤ γ)
    {M : SignalTuple n U →L[ℝ] SignalTuple n U}
    (hM_mem : M ∈ nonnegCLMSet (SignalTuple n U))
    (hM_min : IsMinOn (reducedNonnegCost ϕ u y γ) (nonnegCLMSet (SignalTuple n U)) M) :
    (sampleRowOp ϕ u).comp (M.comp (sampleRowOp ϕ u).adjoint) ∈ nonnegCLMSet W ∧
      IsMinOn (nonnegRegCost ϕ u y γ) (nonnegCLMSet W)
        ((sampleRowOp ϕ u).comp (M.comp (sampleRowOp ϕ u).adjoint)) := by
  refine ⟨conj_adjoint_mem_nonnegCLMSet (sampleRowOp ϕ u) hM_mem, fun Q hQ ↦ ?_⟩
  have hproj_mem :
      (featureSampleProj ϕ u).comp (Q.comp (featureSampleProj ϕ u)) ∈ projectedNonnegSet ϕ u :=
    ⟨Q, hQ, rfl⟩
  rw [projectedNonnegSet_eq_image_nonnegCLMSet] at hproj_mem
  obtain ⟨M', hM'_mem, hM'_eq⟩ := hproj_mem
  dsimp only at hM'_eq
  have hle1 : reducedNonnegCost ϕ u y γ M ≤ reducedNonnegCost ϕ u y γ M' := hM_min hM'_mem
  have hle2 := nonnegRegCost_proj_conj_le ϕ u y hγ Q
  rw [reducedNonnegCost_def, reducedNonnegCost_def, hM'_eq] at hle1
  exact hle1.trans hle2

/-- Conversely, if `Q ∈ nonnegCLMSet W` minimizes `nonnegRegCost ϕ u y γ` on `nonnegCLMSet W` for
`0 ≤ γ`, then there exists `M ∈ nonnegCLMSet (SignalTuple n U)` minimizing `reducedNonnegCost` on
`nonnegCLMSet (SignalTuple n U)` with `Π Q Π = Φ M Φ*`. -/
theorem exists_isMinOn_reducedNonnegCost_of_isMinOn_nonnegRegCost_of_nonneg {n : ℕ}
    (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U) {γ : ℝ} (hγ : 0 ≤ γ)
    {Q : W →L[ℝ] W} (hQ_mem : Q ∈ nonnegCLMSet W)
    (hQ_min : IsMinOn (nonnegRegCost ϕ u y γ) (nonnegCLMSet W) Q) :
    ∃ M ∈ nonnegCLMSet (SignalTuple n U),
      (featureSampleProj ϕ u).comp (Q.comp (featureSampleProj ϕ u)) =
        (sampleRowOp ϕ u).comp (M.comp (sampleRowOp ϕ u).adjoint) ∧
      IsMinOn (reducedNonnegCost ϕ u y γ) (nonnegCLMSet (SignalTuple n U)) M := by
  have hproj_mem :
      (featureSampleProj ϕ u).comp (Q.comp (featureSampleProj ϕ u)) ∈ projectedNonnegSet ϕ u :=
    ⟨Q, hQ_mem, rfl⟩
  rw [projectedNonnegSet_eq_image_nonnegCLMSet] at hproj_mem
  obtain ⟨M, hM_mem, hM_eq⟩ := hproj_mem
  dsimp only at hM_eq
  refine ⟨M, hM_mem, hM_eq.symm, fun M' hM' ↦ ?_⟩
  have hQ'_mem :
      (sampleRowOp ϕ u).comp (M'.comp (sampleRowOp ϕ u).adjoint) ∈ nonnegCLMSet W :=
    conj_adjoint_mem_nonnegCLMSet (sampleRowOp ϕ u) hM'
  calc reducedNonnegCost ϕ u y γ M
      = nonnegRegCost ϕ u y γ ((featureSampleProj ϕ u).comp (Q.comp (featureSampleProj ϕ u))) := by
          rw [reducedNonnegCost_def, hM_eq]
    _ ≤ nonnegRegCost ϕ u y γ Q := nonnegRegCost_proj_conj_le ϕ u y hγ Q
    _ ≤ nonnegRegCost ϕ u y γ ((sampleRowOp ϕ u).comp (M'.comp (sampleRowOp ϕ u).adjoint)) :=
          hQ_min hQ'_mem
    _ = reducedNonnegCost ϕ u y γ M' := rfl

/-- General `0 ≤ γ` equivalence of minimizer existence between `nonnegRegCost` on `nonnegCLMSet W`
and `reducedNonnegCost` on `nonnegCLMSet (SignalTuple n U)`. -/
theorem exists_isMinOn_nonnegRegCost_iff_reducedNonnegCost_of_nonneg {n : ℕ}
    (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U) {γ : ℝ} (hγ : 0 ≤ γ) :
    (∃ Q ∈ nonnegCLMSet W, IsMinOn (nonnegRegCost ϕ u y γ) (nonnegCLMSet W) Q) ↔
      (∃ M ∈ nonnegCLMSet (SignalTuple n U),
        IsMinOn (reducedNonnegCost ϕ u y γ) (nonnegCLMSet (SignalTuple n U)) M) := by
  constructor
  · rintro ⟨Q, hQ_mem, hQ_min⟩
    obtain ⟨M, hM_mem, _, hM_min⟩ :=
      exists_isMinOn_reducedNonnegCost_of_isMinOn_nonnegRegCost_of_nonneg ϕ u y hγ hQ_mem hQ_min
    exact ⟨M, hM_mem, hM_min⟩
  · rintro ⟨M, hM_mem, hM_min⟩
    exact ⟨(sampleRowOp ϕ u).comp (M.comp (sampleRowOp ϕ u).adjoint),
      isMinOn_nonnegRegCost_sampleRowOp_conj_of_nonneg ϕ u y hγ hM_mem hM_min⟩

/-- Representer theorem for nonnegative input-output operators (minimizer existence equivalence):
for `0 < γ` and finite-dimensional `U`, `nonnegRegCost ϕ u y γ` attains a minimum on
`nonnegCLMSet W` if and only if `reducedNonnegCost ϕ u y γ` attains a minimum on
`nonnegCLMSet (SignalTuple n U)`. -/
theorem exists_isMinOn_nonnegRegCost_iff_reducedNonnegCost {n : ℕ}
    (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U) {γ : ℝ} (hγ : 0 < γ) :
    (∃ Q ∈ nonnegCLMSet W, IsMinOn (nonnegRegCost ϕ u y γ) (nonnegCLMSet W) Q) ↔
      (∃ M ∈ nonnegCLMSet (SignalTuple n U),
        IsMinOn (reducedNonnegCost ϕ u y γ) (nonnegCLMSet (SignalTuple n U)) M) :=
  exists_isMinOn_nonnegRegCost_iff_reducedNonnegCost_of_nonneg ϕ u y hγ.le

/-- Representer theorem for nonnegative input-output operators (solution recovery): for `0 < γ` and
finite-dimensional `U`, if `M ∈ nonnegCLMSet (SignalTuple n U)` minimizes `reducedNonnegCost` on
`nonnegCLMSet (SignalTuple n U)`, then `Q̂ = Φ M Φ*` belongs to `nonnegCLMSet W` and minimizes
`nonnegRegCost` on `nonnegCLMSet W`. -/
theorem isMinOn_nonnegRegCost_sampleRowOp_conj {n : ℕ}
    (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U) {γ : ℝ} (hγ : 0 < γ)
    {M : SignalTuple n U →L[ℝ] SignalTuple n U}
    (hM_mem : M ∈ nonnegCLMSet (SignalTuple n U))
    (hM_min : IsMinOn (reducedNonnegCost ϕ u y γ) (nonnegCLMSet (SignalTuple n U)) M) :
    (sampleRowOp ϕ u).comp (M.comp (sampleRowOp ϕ u).adjoint) ∈ nonnegCLMSet W ∧
      IsMinOn (nonnegRegCost ϕ u y γ) (nonnegCLMSet W)
        ((sampleRowOp ϕ u).comp (M.comp (sampleRowOp ϕ u).adjoint)) :=
  isMinOn_nonnegRegCost_sampleRowOp_conj_of_nonneg ϕ u y hγ.le hM_mem hM_min

/-! #### Unconditional coercive attainment on finite-dimensional sample feature subspaces -/

omit [CompleteSpace W] in
private def liftSampleSubspaceCLM {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U) :
    (featureSampleSubspace ϕ u →L[ℝ] featureSampleSubspace ϕ u) →L[ℝ] (W →L[ℝ] W) :=
  (ContinuousLinearMap.compL ℝ W (featureSampleSubspace ϕ u) W
    (featureSampleSubspace ϕ u).subtypeL).comp
      ((ContinuousLinearMap.compL ℝ W (featureSampleSubspace ϕ u)
        (featureSampleSubspace ϕ u)).flip
          (featureSampleSubspace ϕ u).orthogonalProjectionOnto)

omit [CompleteSpace W] in
private theorem liftSampleSubspaceCLM_apply {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U)
    (Q₀ : featureSampleSubspace ϕ u →L[ℝ] featureSampleSubspace ϕ u) :
    liftSampleSubspaceCLM ϕ u Q₀ =
      (featureSampleSubspace ϕ u).subtypeL.comp
        (Q₀.comp (featureSampleSubspace ϕ u).orthogonalProjectionOnto) := by rfl

omit [CompleteSpace W] in
private theorem norm_liftSampleSubspaceCLM {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U)
    (Q₀ : featureSampleSubspace ϕ u →L[ℝ] featureSampleSubspace ϕ u) :
    ‖liftSampleSubspaceCLM ϕ u Q₀‖ = ‖Q₀‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Q₀) fun w ↦ ?_
    rw [liftSampleSubspaceCLM_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Submodule.norm_coe]
    calc ‖Q₀ ((featureSampleSubspace ϕ u).orthogonalProjectionOnto w)‖
        ≤ ‖Q₀‖ * ‖(featureSampleSubspace ϕ u).orthogonalProjectionOnto w‖ := Q₀.le_opNorm _
      _ ≤ ‖Q₀‖ * ‖w‖ :=
          mul_le_mul_of_nonneg_left
            ((featureSampleSubspace ϕ u).norm_orthogonalProjectionOnto_apply_le w)
            (norm_nonneg Q₀)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (liftSampleSubspaceCLM ϕ u Q₀))
      fun x ↦ ?_
    have hx : (featureSampleSubspace ϕ u).orthogonalProjectionOnto (x : W) = x :=
      (featureSampleSubspace ϕ u).orthogonalProjectionOnto_mem_subspace_eq_self x
    have happ : liftSampleSubspaceCLM ϕ u Q₀ (x : W) = (Q₀ x : W) := by
      rw [liftSampleSubspaceCLM_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, hx, Submodule.subtypeL_apply]
    calc ‖Q₀ x‖ = ‖(Q₀ x : W)‖ := (Submodule.norm_coe _).symm
      _ = ‖liftSampleSubspaceCLM ϕ u Q₀ (x : W)‖ := by rw [happ]
      _ ≤ ‖liftSampleSubspaceCLM ϕ u Q₀‖ * ‖(x : W)‖ :=
          (liftSampleSubspaceCLM ϕ u Q₀).le_opNorm (x : W)
      _ = ‖liftSampleSubspaceCLM ϕ u Q₀‖ * ‖x‖ := by rw [Submodule.norm_coe]

omit [CompleteSpace W] in
private theorem liftSampleSubspaceCLM_mem_nonnegCLMSet {n : ℕ}
    (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U)
    {Q₀ : featureSampleSubspace ϕ u →L[ℝ] featureSampleSubspace ϕ u}
    (hQ₀ : Q₀ ∈ nonnegCLMSet (featureSampleSubspace ϕ u)) :
    liftSampleSubspaceCLM ϕ u Q₀ ∈ nonnegCLMSet W := by
  rw [mem_nonnegCLMSet_iff, isNonnegOp_iff]
  intro w
  rw [liftSampleSubspaceCLM_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact isNonnegOp_iff.mp (mem_nonnegCLMSet_iff.mp hQ₀)
    ((featureSampleSubspace ϕ u).orthogonalProjectionOnto w)

private theorem continuous_nonnegRegCost {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U)
    (γ : ℝ) :
    Continuous (nonnegRegCost ϕ u y γ) := by
  have hsum : ∀ s : Finset (Fin n),
      Continuous (fun Q : W →L[ℝ] W ↦
        ∑ i ∈ s, ‖(ϕ (u i)).adjoint (Q (ϕ (u i) (u i))) - y i‖ ^ 2) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert i s hi ih =>
        simp_rw [Finset.sum_insert hi]
        refine Continuous.add ?_ ih
        exact (((ϕ (u i)).adjoint.continuous.comp
          (ContinuousLinearMap.apply ℝ W (ϕ (u i) (u i))).continuous).sub
            continuous_const).norm.pow 2
  have hmis : Continuous (operatorMisfit ϕ u y) := by
    rw [funext (operatorMisfit_apply ϕ u y)]
    exact hsum Finset.univ
  exact hmis.add (continuous_const.mul continuous_norm)

/-- Unconditional attainment on `nonnegCLMSet W`: when `U` is finite-dimensional and `0 < γ`, the
operator-norm regularized objective `nonnegRegCost ϕ u y γ` always attains a global minimum on
`nonnegCLMSet W`. -/
theorem exists_isMinOn_nonnegRegCost {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ Q ∈ nonnegCLMSet W, IsMinOn (nonnegRegCost ϕ u y γ) (nonnegCLMSet W) Q := by
  let E := featureSampleSubspace ϕ u →L[ℝ] featureSampleSubspace ϕ u
  let ι : featureSampleSubspace ϕ u →L[ℝ] W := (featureSampleSubspace ϕ u).subtypeL
  let π : W →L[ℝ] featureSampleSubspace ϕ u :=
    (featureSampleSubspace ϕ u).orthogonalProjectionOnto
  let f : E → ℝ := fun Q₀ ↦ nonnegRegCost ϕ u y γ (liftSampleSubspaceCLM ϕ u Q₀)
  have hf_cont : Continuous f :=
    (continuous_nonnegRegCost ϕ u y γ).comp (liftSampleSubspaceCLM ϕ u).continuous
  let R : ℝ := nonnegRegCost ϕ u y γ 0 / γ
  have hR_nonneg : 0 ≤ R := div_nonneg (nonnegRegCost_nonneg ϕ u y hγ.le 0) hγ.le
  let S : Set E := nonnegCLMSet (featureSampleSubspace ϕ u) ∩ Metric.closedBall 0 R
  have h0_mem : (0 : E) ∈ S :=
    ⟨zero_mem_nonnegCLMSet, by simp [Metric.mem_closedBall, hR_nonneg]⟩
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (0 : E) R).inter_left isClosed_nonnegCLMSet
  obtain ⟨Q₀, hQ₀_S, hQ₀_min⟩ := hS_compact.exists_isMinOn ⟨0, h0_mem⟩ hf_cont.continuousOn
  have hQ₀_cone_min : ∀ Q₁ ∈ nonnegCLMSet (featureSampleSubspace ϕ u), f Q₀ ≤ f Q₁ := by
    intro Q₁ hQ₁
    by_cases hball : Q₁ ∈ Metric.closedBall (0 : E) R
    · exact hQ₀_min ⟨hQ₁, hball⟩
    · have hnorm_gt : R < ‖Q₁‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hball
      have hf0 : f Q₀ ≤ nonnegRegCost ϕ u y γ 0 := by simpa [f] using hQ₀_min h0_mem
      have hf1 : nonnegRegCost ϕ u y γ 0 < f Q₁ := by
        have hmis : 0 ≤ operatorMisfit ϕ u y (liftSampleSubspaceCLM ϕ u Q₁) :=
          operatorMisfit_nonneg ϕ u y _
        have hmul : γ * R < γ * ‖Q₁‖ := mul_lt_mul_of_pos_left hnorm_gt hγ
        have hγR : γ * R = nonnegRegCost ϕ u y γ 0 := mul_div_cancel₀ _ hγ.ne'
        change nonnegRegCost ϕ u y γ 0 <
          operatorMisfit ϕ u y (liftSampleSubspaceCLM ϕ u Q₁) +
            γ * ‖liftSampleSubspaceCLM ϕ u Q₁‖
        rw [norm_liftSampleSubspaceCLM]
        linarith
      exact hf0.trans hf1.le
  refine ⟨liftSampleSubspaceCLM ϕ u Q₀, liftSampleSubspaceCLM_mem_nonnegCLMSet ϕ u hQ₀_S.1,
    fun Q hQ ↦ ?_⟩
  let Q₁ : E := π.comp (Q.comp ι)
  have hQ₁_mem : Q₁ ∈ nonnegCLMSet (featureSampleSubspace ϕ u) := by
    rw [mem_nonnegCLMSet_iff, isNonnegOp_iff]
    intro x
    change 0 ≤ ⟪π (Q (ι x)), x⟫_ℝ
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    exact isNonnegOp_iff.mp (mem_nonnegCLMSet_iff.mp hQ) (ι x)
  have hlift_eq :
      liftSampleSubspaceCLM ϕ u Q₁ =
        (featureSampleProj ϕ u).comp (Q.comp (featureSampleProj ϕ u)) := by
    ext w
    simp only [liftSampleSubspaceCLM_apply, Q₁, ι, π, featureSampleProj_def,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Submodule.starProjection_apply]
  calc nonnegRegCost ϕ u y γ (liftSampleSubspaceCLM ϕ u Q₀)
      ≤ f Q₁ := hQ₀_cone_min Q₁ hQ₁_mem
    _ = nonnegRegCost ϕ u y γ ((featureSampleProj ϕ u).comp (Q.comp (featureSampleProj ϕ u))) := by
          change nonnegRegCost ϕ u y γ (liftSampleSubspaceCLM ϕ u Q₁) = _
          rw [hlift_eq]
    _ ≤ nonnegRegCost ϕ u y γ Q := nonnegRegCost_proj_conj_le ϕ u y hγ.le Q

/-- Unconditional attainment on `nonnegCLMSet (SignalTuple n U)`: when `U` is finite-dimensional
and `0 < γ`, `reducedNonnegCost ϕ u y γ` always attains a global minimum on
`nonnegCLMSet (SignalTuple n U)`. -/
theorem exists_isMinOn_reducedNonnegCost {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ M ∈ nonnegCLMSet (SignalTuple n U),
      IsMinOn (reducedNonnegCost ϕ u y γ) (nonnegCLMSet (SignalTuple n U)) M :=
  (exists_isMinOn_nonnegRegCost_iff_reducedNonnegCost ϕ u y hγ).mp
    (exists_isMinOn_nonnegRegCost ϕ u y hγ)

end FiniteDimensionalRepresenter

end RepresenterNonneg

/-! ### Kernel column operators, Gram square root `K^{1/2}`, norm identity, and Corollary 1 -/

section KernelReformulation

variable {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

omit [CompleteSpace U] in
/-- Kernel column operator `κ(v) : U →L[ℝ] SignalTuple n U` with coordinate blocks `k (u i) v`. -/
def kernelColOp {n : ℕ} (k : U → U → (U →L[ℝ] U)) (u : Fin n → U) (v : U) :
    U →L[ℝ] SignalTuple n U :=
  colCLM (fun i ↦ k (u i) v)

omit [CompleteSpace U] in
theorem kernelColOp_def {n : ℕ} (k : U → U → (U →L[ℝ] U)) (u : Fin n → U) (v : U) :
    kernelColOp k u v = colCLM (fun i ↦ k (u i) v) := by rfl

omit [CompleteSpace U] in
@[simp, grind =]
theorem kernelColOp_apply {n : ℕ} (k : U → U → (U →L[ℝ] U)) (u : Fin n → U) (v x : U)
    (i : Fin n) :
    kernelColOp k u v x i = k (u i) v x := by
  rw [kernelColOp_def, colCLM_apply]

theorem adjoint_kernelColOp {n : ℕ} (k : U → U → (U →L[ℝ] U)) (u : Fin n → U) (v : U) :
    (kernelColOp k u v).adjoint = rowCLM (fun i ↦ (k (u i) v).adjoint) := by
  rw [kernelColOp_def, adjoint_colCLM]

theorem adjoint_kernelColOp_of_isSymmetricKernel {n : ℕ} {k : U → U → (U →L[ℝ] U)}
    (hk : IsSymmetricKernel k) (u : Fin n → U) (v : U) :
    (kernelColOp k u v).adjoint = rowCLM (fun i ↦ k v (u i)) := by
  rw [adjoint_kernelColOp]
  congr 1; funext i
  exact isSymmetricKernel_iff.mp hk (u i) v

/-- Feature-kernel factorization `κ(v) = Φ* ∘L ϕ(v)` for `k = featureKernel ϕ`. -/
theorem kernelColOp_featureKernel_eq {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U) (v : U) :
    kernelColOp (featureKernel ϕ) u v = (sampleRowOp ϕ u).adjoint.comp (ϕ v) := by
  rw [kernelColOp_def, sampleRowOp_def, adjoint_rowCLM_comp]
  congr 1; funext i
  exact featureKernel_def ϕ (u i) v

/-- Kernel-parametrized input-output operator `G v = κ(v)* M (κ(v) v)` associated with an
operator-valued kernel `k`, sample inputs `u`, and `M : SignalTuple n U →L[ℝ] SignalTuple n U`. -/
def kernelInputOutputOp {n : ℕ} (k : U → U → (U →L[ℝ] U)) (u : Fin n → U)
    (M : SignalTuple n U →L[ℝ] SignalTuple n U) (v : U) : U :=
  (kernelColOp k u v).adjoint (M (kernelColOp k u v v))

theorem kernelInputOutputOp_def {n : ℕ} (k : U → U → (U →L[ℝ] U)) (u : Fin n → U)
    (M : SignalTuple n U →L[ℝ] SignalTuple n U) (v : U) :
    kernelInputOutputOp k u M v = (kernelColOp k u v).adjoint (M (kernelColOp k u v v)) := by rfl

@[simp, grind =]
theorem kernelInputOutputOp_apply {n : ℕ} (k : U → U → (U →L[ℝ] U)) (u : Fin n → U)
    (M : SignalTuple n U →L[ℝ] SignalTuple n U) (v : U) :
    kernelInputOutputOp k u M v = (kernelColOp k u v).adjoint (M (kernelColOp k u v v)) := by rfl

/-- Whenever `M ∈ nonnegCLMSet (SignalTuple n U)`, `kernelInputOutputOp k u M` is a nonnegative
input-output operator on `U`. -/
theorem isNonnegOp_kernelInputOutputOp {n : ℕ} (k : U → U → (U →L[ℝ] U)) (u : Fin n → U)
    {M : SignalTuple n U →L[ℝ] SignalTuple n U}
    (hM : M ∈ nonnegCLMSet (SignalTuple n U)) :
    IsNonnegOp (kernelInputOutputOp k u M) :=
  IsNonnegOp.feature_conj (kernelColOp k u) (mem_nonnegCLMSet_iff.mp hM)

/-- Kernel evaluation identity: for `Q̂ = Φ M Φ*`, the sum-of-squares operator
`sosInputOutputOp ϕ Q̂` coincides everywhere with `kernelInputOutputOp (featureKernel ϕ) u M` and
hence depends on `ϕ` solely through `featureKernel ϕ`. -/
theorem sosInputOutputOp_representer_eq_kernelInputOutputOp {n : ℕ}
    (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U)
    (M : SignalTuple n U →L[ℝ] SignalTuple n U) :
    sosInputOutputOp ϕ ((sampleRowOp ϕ u).comp (M.comp (sampleRowOp ϕ u).adjoint)) =
      kernelInputOutputOp (featureKernel ϕ) u M := by
  funext v
  simp [sosInputOutputOp_apply, kernelInputOutputOp_apply, kernelColOp_featureKernel_eq,
    ContinuousLinearMap.adjoint_comp]

/-- Kernel-only expansion of the empirical data misfit `L(Φ M Φ*)`:
`operatorMisfit ϕ u y (Φ M Φ*) = ∑ i, ‖K_i* M (K_i (u i)) - y i‖ ^ 2`, where
`K_i = kernelColOp (featureKernel ϕ) u (u i)`. -/
theorem operatorMisfit_sampleRowOp_conj_eq {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U)
    (M : SignalTuple n U →L[ℝ] SignalTuple n U) :
    operatorMisfit ϕ u y ((sampleRowOp ϕ u).comp (M.comp (sampleRowOp ϕ u).adjoint)) =
      ∑ i : Fin n,
        ‖(kernelColOp (featureKernel ϕ) u (u i)).adjoint
            (M (kernelColOp (featureKernel ϕ) u (u i) (u i))) - y i‖ ^ 2 := by
  rw [operatorMisfit_def, sosInputOutputOp_representer_eq_kernelInputOutputOp, dataMisfit_apply]
  rfl

omit [CompleteSpace U] in
/-- Horizontal assembly of the sample kernel column operators `K_j = kernelColOp k u (u j)` equals
the block Gram operator `gramOp k u`. -/
theorem gramOp_eq_rowCLM_kernelColOp {n : ℕ} (k : U → U → (U →L[ℝ] U)) (u : Fin n → U) :
    gramOp k u = rowCLM (fun j ↦ kernelColOp k u (u j)) := by
  refine ContinuousLinearMap.ext fun v ↦ PiLp.ext fun i ↦ ?_
  rw [gramOp_apply, ← tupleProjCLM_apply i (rowCLM _ v), rowCLM_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tupleProjCLM_apply, kernelColOp_apply]

/-- Factorization `gramOp (featureKernel ϕ) u = Φ* ∘L Φ` in terms of `sampleRowOp ϕ u`. -/
theorem gramOp_featureKernel_eq_adjoint_sampleRowOp_comp {n : ℕ}
    (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U) :
    gramOp (featureKernel ϕ) u = (sampleRowOp ϕ u).adjoint.comp (sampleRowOp ϕ u) := by
  rw [sampleRowOp_def, gramOp_featureKernel_eq_adjoint_comp_rowCLM]

/-! #### Gram operator square root `K^{1/2}` and norm identity -/

/-- Positive operator square root `K^{1/2} = CFC.sqrt (gramOp k u)` of the Gram operator on
`SignalTuple n U` via the continuous functional calculus on real Hilbert spaces. -/
def gramSqrt {n : ℕ} (k : U → U → (U →L[ℝ] U)) (u : Fin n → U) :
    SignalTuple n U →L[ℝ] SignalTuple n U :=
  CFC.sqrt (gramOp k u)

theorem gramSqrt_def {n : ℕ} (k : U → U → (U →L[ℝ] U)) (u : Fin n → U) :
    gramSqrt k u = CFC.sqrt (gramOp k u) := by rfl

theorem isPositive_gramSqrt {n : ℕ} (k : U → U → (U →L[ℝ] U)) (u : Fin n → U) :
    (gramSqrt k u).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg (gramOp k u))

theorem isSelfAdjoint_gramSqrt {n : ℕ} (k : U → U → (U →L[ℝ] U)) (u : Fin n → U) :
    IsSelfAdjoint (gramSqrt k u) :=
  (isPositive_gramSqrt k u).isSelfAdjoint

@[simp]
theorem adjoint_gramSqrt {n : ℕ} (k : U → U → (U →L[ℝ] U)) (u : Fin n → U) :
    (gramSqrt k u).adjoint = gramSqrt k u :=
  (isSelfAdjoint_gramSqrt k u).adjoint_eq

theorem gramSqrt_mem_nonnegCLMSet {n : ℕ} (k : U → U → (U →L[ℝ] U)) (u : Fin n → U) :
    gramSqrt k u ∈ nonnegCLMSet (SignalTuple n U) :=
  mem_nonnegCLMSet_of_isPositive (isPositive_gramSqrt k u)

/-- For any symmetric positive semidefinite kernel `k`, `K^{1/2} ∘L K^{1/2} = K`. -/
theorem gramSqrt_comp_self {n : ℕ} {k : U → U → (U →L[ℝ] U)}
    (hk_sym : IsSymmetricKernel k) (hk_psd : IsPosSemidefKernel k) (u : Fin n → U) :
    (gramSqrt k u).comp (gramSqrt k u) = gramOp k u :=
  CFC.sqrt_mul_sqrt_self (gramOp k u)
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_gramOp hk_sym hk_psd u))

/-- Uniqueness characterization of `gramSqrt k u` as the unique positive square root of
`gramOp k u` when `k` is symmetric and positive semidefinite. -/
theorem eq_gramSqrt_iff {n : ℕ} {k : U → U → (U →L[ℝ] U)}
    (hk_sym : IsSymmetricKernel k) (hk_psd : IsPosSemidefKernel k) (u : Fin n → U)
    {S : SignalTuple n U →L[ℝ] SignalTuple n U} :
    S = gramSqrt k u ↔ S.IsPositive ∧ S.comp S = gramOp k u := by
  constructor
  · rintro rfl
    exact ⟨isPositive_gramSqrt k u, gramSqrt_comp_self hk_sym hk_psd u⟩
  · rintro ⟨hS_pos, hS_sq⟩
    rw [gramSqrt_def]
    exact (CFC.sqrt_unique hS_sq (ContinuousLinearMap.nonneg_iff_isPositive.mpr hS_pos)).symm

/-- For a feature kernel `k = featureKernel ϕ`, the operator modulus `|Φ|` of `sampleRowOp ϕ u`
equals `gramSqrt (featureKernel ϕ) u`. -/
theorem modulus_sampleRowOp_eq_gramSqrt {n : ℕ} (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U) :
    (sampleRowOp ϕ u).modulus = gramSqrt (featureKernel ϕ) u := by
  rw [ContinuousLinearMap.modulus_eq_sqrt, gramSqrt_def,
    gramOp_featureKernel_eq_adjoint_sampleRowOp_comp]

/-- Exact operator-norm identity `‖Φ M Φ*‖ = ‖K^{1/2} M K^{1/2}‖` for all
`M : SignalTuple n U →L[ℝ] SignalTuple n U`, valid on arbitrary real Hilbert spaces `U` and `W`
without any finite-dimensionality restriction. -/
theorem opNorm_sampleRowOp_conj_eq_opNorm_gramSqrt_conj {n : ℕ}
    (ϕ : U → (U →L[ℝ] W)) (u : Fin n → U)
    (M : SignalTuple n U →L[ℝ] SignalTuple n U) :
    ‖(sampleRowOp ϕ u).comp (M.comp (sampleRowOp ϕ u).adjoint)‖ =
      ‖(gramSqrt (featureKernel ϕ) u).comp (M.comp (gramSqrt (featureKernel ϕ) u))‖ := by
  rw [← modulus_sampleRowOp_eq_gramSqrt, ← ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.norm_comp_modulus, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.norm_modulus_comp]

/-! #### Kernel-only objectives, repaired Corollary 1, and unscaled counterexample -/

/-- Repaired `γ`-weighted kernel objective
`(∑ i, ‖K_i* M (K_i (u i)) - y i‖ ^ 2) + γ * ‖K^{1/2} M K^{1/2}‖` on `M ∈ ℬ⁺(Uⁿ)`. -/
def kernelNonnegCost {n : ℕ} (k : U → U → (U →L[ℝ] U)) (u y : Fin n → U) (γ : ℝ)
    (M : SignalTuple n U →L[ℝ] SignalTuple n U) : ℝ :=
  (∑ i : Fin n, ‖(kernelColOp k u (u i)).adjoint (M (kernelColOp k u (u i) (u i))) - y i‖ ^ 2) +
    γ * ‖(gramSqrt k u).comp (M.comp (gramSqrt k u))‖

theorem kernelNonnegCost_def {n : ℕ} (k : U → U → (U →L[ℝ] U)) (u y : Fin n → U) (γ : ℝ)
    (M : SignalTuple n U →L[ℝ] SignalTuple n U) :
    kernelNonnegCost k u y γ M =
      (∑ i : Fin n,
          ‖(kernelColOp k u (u i)).adjoint (M (kernelColOp k u (u i) (u i))) - y i‖ ^ 2) +
        γ * ‖(gramSqrt k u).comp (M.comp (gramSqrt k u))‖ := by rfl

theorem kernelNonnegCost_eq_dataMisfit_add {n : ℕ} (k : U → U → (U →L[ℝ] U)) (u y : Fin n → U)
    (γ : ℝ) (M : SignalTuple n U →L[ℝ] SignalTuple n U) :
    kernelNonnegCost k u y γ M =
      dataMisfit u y (kernelInputOutputOp k u M) +
        γ * ‖(gramSqrt k u).comp (M.comp (gramSqrt k u))‖ := by
  rw [kernelNonnegCost_def, dataMisfit_apply]; rfl

/-- Literal unscaled kernel objective
`(∑ i, ‖K_i* M (K_i (u i)) - y i‖ ^ 2) + ‖K^{1/2} M K^{1/2}‖` omitting the regularization factor
`γ`. -/
def kernelNonnegCostUnscaled {n : ℕ} (k : U → U → (U →L[ℝ] U)) (u y : Fin n → U)
    (M : SignalTuple n U →L[ℝ] SignalTuple n U) : ℝ :=
  (∑ i : Fin n, ‖(kernelColOp k u (u i)).adjoint (M (kernelColOp k u (u i) (u i))) - y i‖ ^ 2) +
    ‖(gramSqrt k u).comp (M.comp (gramSqrt k u))‖

theorem kernelNonnegCostUnscaled_def {n : ℕ} (k : U → U → (U →L[ℝ] U)) (u y : Fin n → U)
    (M : SignalTuple n U →L[ℝ] SignalTuple n U) :
    kernelNonnegCostUnscaled k u y M =
      (∑ i : Fin n,
          ‖(kernelColOp k u (u i)).adjoint (M (kernelColOp k u (u i) (u i))) - y i‖ ^ 2) +
        ‖(gramSqrt k u).comp (M.comp (gramSqrt k u))‖ := by rfl

theorem kernelNonnegCost_one_eq_unscaled {n : ℕ} (k : U → U → (U →L[ℝ] U)) (u y : Fin n → U)
    (M : SignalTuple n U →L[ℝ] SignalTuple n U) :
    kernelNonnegCost k u y 1 M = kernelNonnegCostUnscaled k u y M := by
  simp [kernelNonnegCost_def, kernelNonnegCostUnscaled_def]

/-- Exact equality `reducedNonnegCost ϕ u y γ M = kernelNonnegCost (featureKernel ϕ) u y γ M` for
all `γ : ℝ` and `M : SignalTuple n U →L[ℝ] SignalTuple n U`. -/
theorem reducedNonnegCost_eq_kernelNonnegCost {n : ℕ}
    (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U) (γ : ℝ)
    (M : SignalTuple n U →L[ℝ] SignalTuple n U) :
    reducedNonnegCost ϕ u y γ M = kernelNonnegCost (featureKernel ϕ) u y γ M := by
  rw [reducedNonnegCost_def, nonnegRegCost_def, operatorMisfit_sampleRowOp_conj_eq,
    opNorm_sampleRowOp_conj_eq_opNorm_gramSqrt_conj, kernelNonnegCost_def]

end KernelReformulation

section KernelCorollary

variable {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- General `0 ≤ γ` equivalence between minimizing `nonnegRegCost ϕ u y γ` over `nonnegCLMSet W`
and minimizing `kernelNonnegCost (featureKernel ϕ) u y γ` over `nonnegCLMSet (SignalTuple n U)`. -/
theorem exists_isMinOn_nonnegRegCost_iff_kernelNonnegCost_of_nonneg {n : ℕ}
    (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U) {γ : ℝ} (hγ : 0 ≤ γ) :
    (∃ Q ∈ nonnegCLMSet W, IsMinOn (nonnegRegCost ϕ u y γ) (nonnegCLMSet W) Q) ↔
      (∃ M ∈ nonnegCLMSet (SignalTuple n U),
        IsMinOn (kernelNonnegCost (featureKernel ϕ) u y γ) (nonnegCLMSet (SignalTuple n U)) M) := by
  have hcost : kernelNonnegCost (featureKernel ϕ) u y γ = reducedNonnegCost ϕ u y γ :=
    funext fun M ↦ (reducedNonnegCost_eq_kernelNonnegCost ϕ u y γ M).symm
  rw [hcost]
  exact exists_isMinOn_nonnegRegCost_iff_reducedNonnegCost_of_nonneg ϕ u y hγ

/-- For `0 < γ` and finite-dimensional `U`, `nonnegRegCost ϕ u y γ` attains a minimum on
`nonnegCLMSet W` if and only if `kernelNonnegCost (featureKernel ϕ) u y γ` attains a minimum on
`nonnegCLMSet (SignalTuple n U)`. -/
theorem exists_isMinOn_nonnegRegCost_iff_kernelNonnegCost {n : ℕ}
    (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U) {γ : ℝ} (hγ : 0 < γ) :
    (∃ Q ∈ nonnegCLMSet W, IsMinOn (nonnegRegCost ϕ u y γ) (nonnegCLMSet W) Q) ↔
      (∃ M ∈ nonnegCLMSet (SignalTuple n U),
        IsMinOn (kernelNonnegCost (featureKernel ϕ) u y γ) (nonnegCLMSet (SignalTuple n U)) M) :=
  exists_isMinOn_nonnegRegCost_iff_kernelNonnegCost_of_nonneg ϕ u y hγ.le

/-- Unconditional attainment of `kernelNonnegCost (featureKernel ϕ) u y γ` on
`nonnegCLMSet (SignalTuple n U)` for finite-dimensional `U` and `0 < γ`. -/
theorem exists_isMinOn_kernelNonnegCost {n : ℕ}
    (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U) {γ : ℝ} (hγ : 0 < γ) :
    ∃ M ∈ nonnegCLMSet (SignalTuple n U),
      IsMinOn (kernelNonnegCost (featureKernel ϕ) u y γ) (nonnegCLMSet (SignalTuple n U)) M :=
  (exists_isMinOn_nonnegRegCost_iff_kernelNonnegCost ϕ u y hγ).mp
    (exists_isMinOn_nonnegRegCost ϕ u y hγ)

/-- General `0 ≤ γ` kernel representer corollary: if `M ∈ nonnegCLMSet (SignalTuple n U)` minimizes
`kernelNonnegCost (featureKernel ϕ) u y γ` on `nonnegCLMSet (SignalTuple n U)`, then `Q̂ = Φ M Φ*`
belongs to `nonnegCLMSet W`, minimizes `nonnegRegCost ϕ u y γ` on `nonnegCLMSet W`, and induces the
nonnegative input-output operator `kernelInputOutputOp (featureKernel ϕ) u M`. -/
theorem isMinOn_nonnegRegCost_and_eq_kernelInputOutputOp_of_nonneg {n : ℕ}
    (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U) {γ : ℝ} (hγ : 0 ≤ γ)
    {M : SignalTuple n U →L[ℝ] SignalTuple n U}
    (hM_mem : M ∈ nonnegCLMSet (SignalTuple n U))
    (hM_min : IsMinOn (kernelNonnegCost (featureKernel ϕ) u y γ)
      (nonnegCLMSet (SignalTuple n U)) M) :
    let Qhat := (sampleRowOp ϕ u).comp (M.comp (sampleRowOp ϕ u).adjoint)
    Qhat ∈ nonnegCLMSet W ∧
      IsMinOn (nonnegRegCost ϕ u y γ) (nonnegCLMSet W) Qhat ∧
      sosInputOutputOp ϕ Qhat = kernelInputOutputOp (featureKernel ϕ) u M := by
  have hred_min : IsMinOn (reducedNonnegCost ϕ u y γ) (nonnegCLMSet (SignalTuple n U)) M := by
    intro M' hM'
    simpa only [reducedNonnegCost_eq_kernelNonnegCost] using hM_min hM'
  obtain ⟨hQhat_mem, hQhat_min⟩ :=
    isMinOn_nonnegRegCost_sampleRowOp_conj_of_nonneg ϕ u y hγ hM_mem hred_min
  exact ⟨hQhat_mem, hQhat_min, sosInputOutputOp_representer_eq_kernelInputOutputOp ϕ u M⟩

/-- Repaired kernel representer corollary for `0 < γ`: if `M ∈ nonnegCLMSet (SignalTuple n U)`
minimizes `kernelNonnegCost (featureKernel ϕ) u y γ` on `nonnegCLMSet (SignalTuple n U)`, then
`Q̂ = Φ M Φ*` belongs to `nonnegCLMSet W`, minimizes `nonnegRegCost ϕ u y γ` on `nonnegCLMSet W`,
and induces `sosInputOutputOp ϕ Q̂ = kernelInputOutputOp (featureKernel ϕ) u M`. -/
theorem isMinOn_nonnegRegCost_and_eq_kernelInputOutputOp {n : ℕ}
    (ϕ : U → (U →L[ℝ] W)) (u y : Fin n → U) {γ : ℝ} (hγ : 0 < γ)
    {M : SignalTuple n U →L[ℝ] SignalTuple n U}
    (hM_mem : M ∈ nonnegCLMSet (SignalTuple n U))
    (hM_min : IsMinOn (kernelNonnegCost (featureKernel ϕ) u y γ)
      (nonnegCLMSet (SignalTuple n U)) M) :
    let Qhat := (sampleRowOp ϕ u).comp (M.comp (sampleRowOp ϕ u).adjoint)
    Qhat ∈ nonnegCLMSet W ∧
      IsMinOn (nonnegRegCost ϕ u y γ) (nonnegCLMSet W) Qhat ∧
      sosInputOutputOp ϕ Qhat = kernelInputOutputOp (featureKernel ϕ) u M :=
  isMinOn_nonnegRegCost_and_eq_kernelInputOutputOp_of_nonneg ϕ u y hγ.le hM_mem hM_min

end KernelCorollary

/-! ### Counterexample to the literal unscaled kernel objective (`γ ≠ 1`) -/

section UnscaledKernelCounterexample

private theorem signalTuple_one_u1_eq_smul (z : SignalTuple 1 (EuclideanSpace ℝ (Fin 1))) :
    z = (z 0 0) • tupleSingleCLM 1 (EuclideanSpace ℝ (Fin 1)) 0
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
  refine PiLp.ext fun i ↦ ?_; fin_cases i
  refine PiLp.ext fun j ↦ ?_; fin_cases j
  simp

private theorem clm_signalTuple_one_u1_eq_smul
    (M : SignalTuple 1 (EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      SignalTuple 1 (EuclideanSpace ℝ (Fin 1))) :
    M = (M (tupleSingleCLM 1 (EuclideanSpace ℝ (Fin 1)) 0
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) 0 0) •
      (1 : SignalTuple 1 (EuclideanSpace ℝ (Fin 1)) →L[ℝ]
        SignalTuple 1 (EuclideanSpace ℝ (Fin 1))) := by
  set v₀ : SignalTuple 1 (EuclideanSpace ℝ (Fin 1)) :=
    tupleSingleCLM 1 (EuclideanSpace ℝ (Fin 1)) 0 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  refine ContinuousLinearMap.ext fun z ↦ ?_
  calc M z = M ((z 0 0) • v₀) := by rw [← signalTuple_one_u1_eq_smul z]
    _ = (z 0 0) • ((M v₀ 0 0) • v₀) := by rw [map_smul, ← signalTuple_one_u1_eq_smul (M v₀)]
    _ = (M v₀ 0 0) • ((z 0 0) • v₀) := smul_comm _ _ _
    _ = (M v₀ 0 0) • z := by rw [← signalTuple_one_u1_eq_smul z]
    _ = ((M v₀ 0 0) • (1 : SignalTuple 1 (EuclideanSpace ℝ (Fin 1)) →L[ℝ]
          SignalTuple 1 (EuclideanSpace ℝ (Fin 1)))) z := by simp [smul_apply]

/-- Counterexample showing that omitting `γ` in the kernel objective invalidates the representer
recovery for `γ ≠ 1`: on `U = W = EuclideanSpace ℝ (Fin 1)` (`FiniteDimensional ℝ U`) with
`ϕ _ = id`, `n = 1`, `u 0 = e₀`, `y 0 = 2 • e₀`, and `γ = 10 > 0`, the operator
`M₁ = (3 / 2) • 1 ∈ nonnegCLMSet (SignalTuple 1 U)` is the unique global minimizer of
`kernelNonnegCostUnscaled (featureKernel ϕ) u y` on `nonnegCLMSet (SignalTuple 1 U)`, yet
`Q̂ = Φ M₁ Φ*` is not a minimizer of `nonnegRegCost ϕ u y 10` on `nonnegCLMSet W` (nor is `Φ M Φ*`
for any minimizer `M` of `kernelNonnegCostUnscaled`). -/
theorem exists_minimizer_kernelNonnegCostUnscaled_not_minimizer_nonnegRegCost :
    let U1 := EuclideanSpace ℝ (Fin 1)
    let ϕ : U1 → (U1 →L[ℝ] U1) := fun _ ↦ ContinuousLinearMap.id ℝ U1
    let u : Fin 1 → U1 := fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let y : Fin 1 → U1 := fun _ ↦ EuclideanSpace.single (0 : Fin 1) (2 : ℝ)
    let γ : ℝ := 10
    let M₁ : SignalTuple 1 U1 →L[ℝ] SignalTuple 1 U1 := (3 / 2 : ℝ) • 1
    0 < γ ∧
      M₁ ∈ nonnegCLMSet (SignalTuple 1 U1) ∧
      IsMinOn (kernelNonnegCostUnscaled (featureKernel ϕ) u y)
        (nonnegCLMSet (SignalTuple 1 U1)) M₁ ∧
      (∀ M ∈ nonnegCLMSet (SignalTuple 1 U1),
        IsMinOn (kernelNonnegCostUnscaled (featureKernel ϕ) u y)
          (nonnegCLMSet (SignalTuple 1 U1)) M → M = M₁) ∧
      ¬ IsMinOn (nonnegRegCost ϕ u y γ) (nonnegCLMSet U1)
          ((sampleRowOp ϕ u).comp (M₁.comp (sampleRowOp ϕ u).adjoint)) := by
  intro U1 ϕ u y γ M₁
  set e₀ : U1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  set v₀ : SignalTuple 1 U1 := tupleSingleCLM 1 U1 0 e₀
  have hv₀0 : v₀ 0 = e₀ := by simp [v₀, tupleSingleCLM_apply]
  have he₀_norm : ‖e₀‖ = 1 := by
    have he₀_sq : ‖e₀‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; simp [e₀]
    nlinarith [norm_nonneg e₀]
  have hv₀_norm : ‖v₀‖ = 1 := by
    have hv₀_sq : ‖v₀‖ ^ 2 = 1 := by
      rw [norm_signalTuple_sq, Fin.sum_univ_one, hv₀0, he₀_norm]; norm_num
    nlinarith [norm_nonneg v₀]
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv₀_norm; norm_num at hv₀_norm
  have hnt_tuple : Nontrivial (SignalTuple 1 U1) := ⟨⟨v₀, 0, hv₀_ne⟩⟩
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he₀_norm; norm_num at he₀_norm
  have hnt_u1 : Nontrivial U1 := ⟨⟨e₀, 0, he₀_ne⟩⟩
  have hy0 : y 0 = (2 : ℝ) • e₀ := by
    refine PiLp.ext fun i ↦ ?_; fin_cases i; rw [PiLp.smul_apply]; simp [y, e₀]
  have hfk : ∀ a b : U1, featureKernel ϕ a b = 1 := fun a b ↦ by
    ext x; simp [featureKernel_apply, ϕ, ContinuousLinearMap.adjoint_id]
  have hgram : gramOp (featureKernel ϕ) u = 1 := by
    rw [gramOp_def]
    have hmat : (Matrix.of fun i j : Fin 1 ↦ featureKernel ϕ (u i) (u j)) = 1 := by
      ext i j x; fin_cases i; fin_cases j; simp [hfk]
    rw [hmat, blockCLM_one]
  have hsqrt : gramSqrt (featureKernel ϕ) u = 1 := by
    symm
    refine (eq_gramSqrt_iff (isSymmetricKernel_featureKernel ϕ)
      (isPosSemidefKernel_featureKernel ϕ) u).mpr ⟨ContinuousLinearMap.isPositive_one, ?_⟩
    rw [hgram]; rfl
  have hkcol : kernelColOp (featureKernel ϕ) u (u 0) = tupleSingleCLM 1 U1 0 := by
    refine ContinuousLinearMap.ext fun x ↦ PiLp.ext fun i ↦ ?_; fin_cases i
    simp [kernelColOp_apply, hfk]
  have hcost_formula : ∀ {c : ℝ}, 0 ≤ c →
      kernelNonnegCostUnscaled (featureKernel ϕ) u y
        (c • (1 : SignalTuple 1 U1 →L[ℝ] SignalTuple 1 U1)) = (c - 2) ^ 2 + c := by
    intro c hc
    rw [kernelNonnegCostUnscaled_def, Fin.sum_univ_one, hkcol, adjoint_tupleSingleCLM, hsqrt]
    have h1 : tupleSingleCLM 1 U1 0 (u 0) = v₀ := rfl
    have h2 : tupleProjCLM 1 U1 0 ((c • (1 : SignalTuple 1 U1 →L[ℝ] SignalTuple 1 U1)) v₀) - y 0 =
        (c - 2) • e₀ := by
      rw [smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, map_smul,
        tupleProjCLM_apply, hv₀0, hy0, ← sub_smul]
    have h3 : (1 : SignalTuple 1 U1 →L[ℝ] SignalTuple 1 U1).comp
        ((c • (1 : SignalTuple 1 U1 →L[ℝ] SignalTuple 1 U1)).comp
          (1 : SignalTuple 1 U1 →L[ℝ] SignalTuple 1 U1)) =
          c • (1 : SignalTuple 1 U1 →L[ℝ] SignalTuple 1 U1) := by ext z; simp
    rw [h1, h2, h3, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, sq_abs, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hc, norm_one, mul_one]
  have hcoeff_nonneg : ∀ {M : SignalTuple 1 U1 →L[ℝ] SignalTuple 1 U1},
      M ∈ nonnegCLMSet (SignalTuple 1 U1) → 0 ≤ M v₀ 0 0 := fun {M} hM ↦ by
    have hinner := isNonnegOp_iff.mp (mem_nonnegCLMSet_iff.mp hM) v₀
    rw [inner_signalTuple, Fin.sum_univ_one, hv₀0, PiLp.inner_apply, Fin.sum_univ_one] at hinner
    simpa [e₀] using hinner
  have hM₁_mem : M₁ ∈ nonnegCLMSet (SignalTuple 1 U1) :=
    smul_mem_nonnegCLMSet (by norm_num : (0 : ℝ) ≤ 3 / 2) one_mem_nonnegCLMSet
  have hM₁_val : kernelNonnegCostUnscaled (featureKernel ϕ) u y M₁ = 7 / 4 := by
    change kernelNonnegCostUnscaled (featureKernel ϕ) u y ((3 / 2 : ℝ) • 1) = 7 / 4
    rw [hcost_formula (by norm_num : (0 : ℝ) ≤ 3 / 2)]; norm_num
  have hM₁_min : IsMinOn (kernelNonnegCostUnscaled (featureKernel ϕ) u y)
      (nonnegCLMSet (SignalTuple 1 U1)) M₁ := fun M hM ↦ by
    change kernelNonnegCostUnscaled (featureKernel ϕ) u y M₁ ≤
      kernelNonnegCostUnscaled (featureKernel ϕ) u y M
    rw [hM₁_val, clm_signalTuple_one_u1_eq_smul M, hcost_formula (hcoeff_nonneg hM)]
    nlinarith [sq_nonneg (M v₀ 0 0 - 3 / 2)]
  have hM₁_unique : ∀ M ∈ nonnegCLMSet (SignalTuple 1 U1),
      IsMinOn (kernelNonnegCostUnscaled (featureKernel ϕ) u y)
        (nonnegCLMSet (SignalTuple 1 U1)) M → M = M₁ := fun M hM hmin ↦ by
    have hle : kernelNonnegCostUnscaled (featureKernel ϕ) u y M ≤
        kernelNonnegCostUnscaled (featureKernel ϕ) u y M₁ := hmin hM₁_mem
    rw [clm_signalTuple_one_u1_eq_smul M, hcost_formula (hcoeff_nonneg hM), hM₁_val] at hle
    have hc_eq : M v₀ 0 0 = 3 / 2 := by nlinarith [sq_nonneg (M v₀ 0 0 - 3 / 2)]
    rw [clm_signalTuple_one_u1_eq_smul M, hc_eq]
  have hnot_min :
      ¬ IsMinOn (nonnegRegCost ϕ u y γ) (nonnegCLMSet U1)
          ((sampleRowOp ϕ u).comp (M₁.comp (sampleRowOp ϕ u).adjoint)) := by
    set Qhat : U1 →L[ℝ] U1 := (sampleRowOp ϕ u).comp (M₁.comp (sampleRowOp ϕ u).adjoint)
    have hQhat_eq : Qhat = (3 / 2 : ℝ) • (1 : U1 →L[ℝ] U1) := by
      ext x; simp [Qhat, M₁, sampleRowOp_apply, adjoint_sampleRowOp_apply, ϕ,
        ContinuousLinearMap.adjoint_id]
    have hcostQhat : nonnegRegCost ϕ u y γ Qhat = 61 / 4 := by
      rw [nonnegRegCost_apply, Fin.sum_univ_one, hQhat_eq]
      have hres : (ϕ (u 0)).adjoint (((3 / 2 : ℝ) • (1 : U1 →L[ℝ] U1)) (ϕ (u 0) (u 0))) - y 0 =
          (-1 / 2 : ℝ) • e₀ := by
        simp only [ϕ, ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id, smul_apply,
          ContinuousLinearMap.one_def, hy0]
        change (3 / 2 : ℝ) • e₀ - (2 : ℝ) • e₀ = (-1 / 2 : ℝ) • e₀
        rw [← sub_smul]; norm_num
      rw [hres, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, norm_smul, Real.norm_eq_abs,
        norm_one, mul_one]; norm_num [γ]
    have hcost0 : nonnegRegCost ϕ u y γ 0 = 4 := by
      rw [nonnegRegCost_apply, Fin.sum_univ_one, hy0]
      simp only [zero_apply, map_zero, zero_sub, norm_neg, norm_zero, mul_zero, add_zero]
      rw [norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]; norm_num
    intro hmin
    have hle : nonnegRegCost ϕ u y γ Qhat ≤ nonnegRegCost ϕ u y γ 0 := hmin zero_mem_nonnegCLMSet
    rw [hcostQhat, hcost0] at hle; norm_num at hle
  exact ⟨by norm_num [γ], hM₁_mem, hM₁_min, hM₁_unique, hnot_min⟩

end UnscaledKernelCounterexample

end Papers.arxiv_2404_08297
