module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliy A. Es'kin, Alexey O. Malkhanov,
   Mikhail E. Smorkalov, "Are Two Hidden Layers Still Enough for the Physics-Informed Neural
   Networks?", arXiv:2412.19235, https://arxiv.org/abs/2412.19235, DOI:
   https://doi.org/10.1016/j.jcp.2025.114085. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2412_19235.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Deterministic Initialization of Sigmoid PINNs (`arXiv:2412.19235v1`, Section 2)

Formalization of Section 2 (*Strictly deterministic initialization of the weights and biases*) of
Vasiliy A. Es'kin, Alexey O. Malkhanov, and Mikhail E. Smorkalov, *Are Two Hidden Layers Still
Enough for the Physics-Informed Neural Networks?* (`arXiv:2412.19235v1`,
`Eskin_tinyPINN_2024_arxiv.tex`), under standard Lean axioms:

1. **Suggestion 1 — Sigmoid universal approximation for ODE trajectories**: every scalar continuous
   trajectory `u : ℝ → ℝ` on `[x₀, X]` is uniformly approximable within `ε > 0` by a
   `SingleHiddenPINN N` (`exists_singleHiddenPINN_approx_Icc`), and every continuous vector
   trajectory `u : ℝ → EuclideanSpace ℝ (Fin n)` on `[x₀, X]` is uniformly approximable within
   `ε > 0` by a `SystemPINN n N` (`exists_systemPINN_approx_Icc`).
2. **Suggestion 2 & Algorithm 1**: exact spatial derivative and unique global
   maximizer `x = x_{k+1}` of the `k`-th hidden-neuron response
   (`isMaxOn_deriv_alg1HiddenNeuron_univ_iff`),
   exact normalization, zero mean, and `2 / (N + 1)` variance of Glorot uniform output-layer
   initialization (`integral_glorotUniform_density`, `integral_glorotUniform_mean`,
   `integral_glorotUniform_variance`), and exact initial-value offset of `alg1Init`.
3. **Discussion & Suggestion 3 / Algorithm 2 (Eqs. (14)–(16), Algorithm 2)**:
   cell-boundary derivative formula (`deriv_eval_at_gridPoint_succ`), resonant single-neuron
   derivative term `resonantDerivTerm` (Eq. (15)) and diagonal/off-diagonal decomposition
   (`deriv_eval_eq_resonant_add_offDiag`), quantitative geometric-series exponential tail bound on
   neighbor-neuron crosstalk (`abs_deriv_eval_sub_resonantDerivTerm_le`), exact single-neuron
   Euler-slope matching (`resonantDerivTerm_alg2InitComponent_eq`, Eq. (16)), zero-operator
   exactness, and exact initial-condition defect at `x₀` (`alg2InitComponent_eval_init_sub`).
4. **Intended-domain benchmark instantiations (Examples 1–4)**: closed-form weight, derivative, and
   monotonicity properties of `alg2InitSystem` on the harmonic oscillator (`harmonicAlg2Init`) and
   on the charged-sphere radial potential (`chargedSphereAlg2Init`).

## Main declarations

- `Papers.arxiv_2412_19235.exists_singleHiddenPINN_approx_Icc`,
  `Papers.arxiv_2412_19235.exists_systemPINN_approx_Icc`.
- `Papers.arxiv_2412_19235.alg1HiddenNeuron`, `Papers.arxiv_2412_19235.hasDerivAt_alg1HiddenNeuron`,
  `Papers.arxiv_2412_19235.deriv_alg1HiddenNeuron`,
  `Papers.arxiv_2412_19235.deriv_alg1HiddenNeuron_le_quarter`,
  `Papers.arxiv_2412_19235.isMaxOn_deriv_alg1HiddenNeuron_univ_iff`,
  `Papers.arxiv_2412_19235.isMaxOn_deriv_alg1HiddenNeuron_zero_left_iff`,
  `Papers.arxiv_2412_19235.glorotHalfWidth`, `Papers.arxiv_2412_19235.glorotVariance`,
  `Papers.arxiv_2412_19235.integral_glorotUniform_density`,
  `Papers.arxiv_2412_19235.integral_glorotUniform_mean`,
  `Papers.arxiv_2412_19235.integral_glorotUniform_variance`,
  `Papers.arxiv_2412_19235.alg1Init_eval_init_sub`.
- `resonantDerivTerm`, `deriv_eval_at_gridPoint_succ`,
  `Papers.arxiv_2412_19235.deriv_eval_eq_resonant_add_offDiag`,
  `Papers.arxiv_2412_19235.abs_deriv_eval_sub_resonantDerivTerm_le`,
  `Papers.arxiv_2412_19235.resonantDerivTerm_alg2InitComponent_eq`,
  `Papers.arxiv_2412_19235.alg2InitComponent_eval_eq_init_of_op_zero`,
  `Papers.arxiv_2412_19235.isODESolutionOn_alg2InitSystem_zero_op`,
  `Papers.arxiv_2412_19235.alg2InitComponent_eval_init_sub`.
- `Papers.arxiv_2412_19235.harmonicAlg2Init`, `Papers.arxiv_2412_19235.harmonicAlg2Init_first_eval`,
  `Papers.arxiv_2412_19235.harmonicAlg2Init_second_strictAnti`,
  `Papers.arxiv_2412_19235.chargedSphereVecOp`, `Papers.arxiv_2412_19235.chargedSphereAlg2Init`,
  `Papers.arxiv_2412_19235.chargedSphereAlg2Init_strictAnti`.

## Source correspondence

- Section 2, Suggestion 1 (lines 277–284): `exists_singleHiddenPINN_approx_Icc`,
  `exists_systemPINN_approx_Icc`.
- Section 2, Suggestion 2 & Algorithm 1 (lines 286–318): `alg1HiddenNeuron`,
  `isMaxOn_deriv_alg1HiddenNeuron_univ_iff`, `glorotHalfWidth`, `glorotVariance`,
  `integral_glorotUniform_density`, `integral_glorotUniform_mean`,
  `integral_glorotUniform_variance`, `alg1Init_eval_init_sub`.
- Section 2.1.4 & Suggestion 3 / Algorithm 2 (Eqs. (14)–(16), Algorithm 2,
  lines 550–596): `deriv_eval_at_gridPoint_succ`, `resonantDerivTerm`,
  `deriv_eval_eq_resonant_add_offDiag`, `abs_deriv_eval_sub_resonantDerivTerm_le`,
  `resonantDerivTerm_alg2InitComponent_eq`, `alg2InitComponent_eval_eq_init_of_op_zero`,
  `alg2InitComponent_eval_init_sub`.
- Section 2.1.1–2.1.3 & 2.2.1–2.2.2 (Examples 1–4, Eqs. (9)–(13)):
  `harmonicAlg2Init`, `harmonicAlg2Init_first_eval`, `harmonicAlg2Init_second_strictAnti`,
  `chargedSphereAlg2Init`, `chargedSphereAlg2Init_strictAnti`.

## Formalization notes

Both `alg1Init` and `alg2InitComponent` set `b2 = u(x₀)` without subtracting the nonzero sigmoid
tails `∑ k, w2 k * σ(-2 (k + 1) Δζ)` at `x₀` (quantified exactly in `alg1Init_eval_init_sub` and
`alg2InitComponent_eval_init_sub`, and later compensated in Section 4's Algorithm 3).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2412_19235

/-! ### 1. Suggestion 1: Sigmoid Universal Approximation for ODE Trajectories -/

section UniversalApproximation

/-- **Suggestion 1 (Scalar Trajectory Universal Approximation)**: every scalar function `u : ℝ → ℝ`
continuous on `[x₀, X]` can be uniformly approximated within any `ε > 0` by a
`SingleHiddenPINN N`. -/
theorem exists_singleHiddenPINN_approx_Icc {x₀ X ε : ℝ} {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc x₀ X)) (hε : 0 < ε) :
    ∃ (N : ℕ) (θ : SingleHiddenPINN N),
      ∀ x ∈ Set.Icc x₀ X, |θ.eval x - u x| < ε := by
  obtain ⟨N, w1, b1, w2, b2, happrox⟩ :=
    NeuralNetwork.exists_singleHiddenLayer1D_sigmoid_approx_Icc hu hε
  refine ⟨N, ⟨w1, b1, w2, b2⟩, fun x hx ↦ ?_⟩
  rw [SingleHiddenPINN.eval_mk,
    ← NeuralNetwork.ANN.realize_singleHiddenLayer1D w1 b1 w2 b2 Real.sigmoid (fun _ ↦ x)]
  exact happrox x hx

private def padSingleHiddenPINN {M N : ℕ} (θ : SingleHiddenPINN M) : SingleHiddenPINN N where
  w1 k := if h : k.val < M then θ.w1 ⟨k.val, h⟩ else 0
  b1 k := if h : k.val < M then θ.b1 ⟨k.val, h⟩ else 0
  w2 k := if h : k.val < M then θ.w2 ⟨k.val, h⟩ else 0
  b2 := θ.b2

private lemma eval_padSingleHiddenPINN {M N : ℕ} (hMN : M ≤ N) (θ : SingleHiddenPINN M)
    (x : ℝ) : (padSingleHiddenPINN (N := N) θ).eval x = θ.eval x := by
  rw [SingleHiddenPINN.eval_def, SingleHiddenPINN.eval_def]
  congr 1
  let emb : Fin M ↪ Fin N := ⟨fun j ↦ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hMN⟩,
    fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩
  have hsub : (∑ k ∈ Finset.univ.map emb,
      (padSingleHiddenPINN (N := N) θ).w2 k *
        Real.sigmoid ((padSingleHiddenPINN (N := N) θ).w1 k * x +
          (padSingleHiddenPINN (N := N) θ).b1 k)) =
      ∑ k : Fin N, (padSingleHiddenPINN (N := N) θ).w2 k *
        Real.sigmoid ((padSingleHiddenPINN (N := N) θ).w1 k * x +
          (padSingleHiddenPINN (N := N) θ).b1 k) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    have hnot : ¬ k.val < M := fun hlt ↦
      hk (Finset.mem_map.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, rfl⟩)
    simp [padSingleHiddenPINN, hnot]
  rw [← hsub, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hemb : emb j = ⟨j.val, Nat.lt_of_lt_of_le j.isLt hMN⟩ := rfl
  rw [hemb]
  simp [padSingleHiddenPINN, j.isLt]

/-- **Suggestion 1 (Multi-Component Trajectory Universal Approximation)**: every continuous vector
trajectory `u : ℝ → EuclideanSpace ℝ (Fin n)` on `[x₀, X]` can be uniformly approximated in
Euclidean norm within any `ε > 0` by a shared-width `SystemPINN n N`. -/
theorem exists_systemPINN_approx_Icc {n : ℕ} {x₀ X ε : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : ContinuousOn u (Set.Icc x₀ X)) (hε : 0 < ε) :
    ∃ (N : ℕ) (Θ : SystemPINN n N),
      ∀ x ∈ Set.Icc x₀ X, ‖evalSystem Θ x - u x‖ < ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, Fin.elim0, fun x _ ↦ ?_⟩
    have hsub : evalSystem (Fin.elim0 : SystemPINN 0 0) x - u x = 0 :=
      Subsingleton.elim _ 0
    rw [hsub, norm_zero]; exact hε
  · have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hcomp : ∀ l : Fin n, ∃ (M : ℕ) (θ : SingleHiddenPINN M),
        ∀ x ∈ Set.Icc x₀ X, |θ.eval x - u x l| < ε / (n : ℝ) := fun l ↦
      exists_singleHiddenPINN_approx_Icc
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) l).comp_continuousOn hu)
        (div_pos hε hn_real)
    choose M θ hθ using hcomp
    let N : ℕ := Finset.univ.sup M
    let Θ : SystemPINN n N := fun l ↦ padSingleHiddenPINN (θ l)
    refine ⟨N, Θ, fun x hx ↦ ?_⟩
    have hcoord : ∀ l : Fin n, |(Θ l).eval x - u x l| < ε / (n : ℝ) := fun l ↦ by
      rw [eval_padSingleHiddenPINN (Finset.le_sup (f := M) (Finset.mem_univ l))]
      exact hθ l x hx
    have hsq : ‖evalSystem Θ x - u x‖ ^ 2 < ε ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hsum_lt : (∑ l : Fin n, (evalSystem Θ x l - u x l) ^ 2) <
          ∑ _l : Fin n, (ε / (n : ℝ)) ^ 2 := by
        have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
          Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
        refine Finset.sum_lt_sum_of_nonempty hne fun l _ ↦ ?_
        rw [evalSystem_apply]
        exact sq_lt_sq.mpr (by rw [abs_of_pos (div_pos hε hn_real)]; exact hcoord l)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hrhs : (∑ _l : Fin n, (ε / (n : ℝ)) ^ 2) ≤ ε ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have heq : (n : ℝ) * (ε / (n : ℝ)) ^ 2 = ε ^ 2 / (n : ℝ) := by
          field_simp [hn_real.ne']
        rw [heq]
        exact div_le_self (sq_nonneg ε) hn1
      exact lt_of_lt_of_le hsum_lt hrhs
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

end UniversalApproximation

/-! ### 2. Suggestion 2 & Algorithm 1: Hidden Neuron Peak Response and Glorot Output Scale -/

section Algorithm1

/-- Activation profile `x ↦ σ(w1_k x + b1_k)` of the `k`-th hidden neuron under `alg1Init`. -/
@[expose] noncomputable def alg1HiddenNeuron (x₀ X : ℝ) (N : ℕ) (k : Fin N) (x : ℝ) : ℝ :=
  Real.sigmoid ((alg1Init x₀ X N 0 0).w1 k * x + (alg1Init x₀ X N 0 0).b1 k)

lemma alg1HiddenNeuron_def (x₀ X : ℝ) (N : ℕ) (k : Fin N) (x : ℝ) :
    alg1HiddenNeuron x₀ X N k x =
      Real.sigmoid ((alg1Init x₀ X N 0 0).w1 k * x + (alg1Init x₀ X N 0 0).b1 k) := rfl

/-- In `alg1HiddenNeuron`, unit weight and cell-endpoint bias shift `Real.sigmoid` to center
`gridPoint x₀ (gridStep x₀ X N) (k + 1)`. -/
@[grind =]
theorem alg1HiddenNeuron_eq (x₀ X : ℝ) (N : ℕ) (k : Fin N) (x : ℝ) :
    alg1HiddenNeuron x₀ X N k x =
      Real.sigmoid (x - gridPoint x₀ (gridStep x₀ X N) (k.val + 1)) := by
  rw [alg1HiddenNeuron_def, alg1Init_w1, alg1Init_b1, one_mul, sub_eq_add_neg]

/-- Spatial derivative `HasDerivAt` of `alg1HiddenNeuron x₀ X N k`. -/
theorem hasDerivAt_alg1HiddenNeuron (x₀ X : ℝ) (N : ℕ) (k : Fin N) (x : ℝ) :
    HasDerivAt (alg1HiddenNeuron x₀ X N k)
      (deriv Real.sigmoid (x - gridPoint x₀ (gridStep x₀ X N) (k.val + 1))) x := by
  rw [funext (alg1HiddenNeuron_eq x₀ X N k), Real.deriv_sigmoid_apply]
  have hlin : HasDerivAt (fun y ↦ y - gridPoint x₀ (gridStep x₀ X N) (k.val + 1)) 1 x :=
    (hasDerivAt_id' x).sub_const _
  exact ((Real.hasDerivAt_sigmoid _).comp x hlin).congr_deriv (mul_one _)

/-- Spatial derivative formula for `alg1HiddenNeuron x₀ X N k`. -/
@[simp, grind =]
theorem deriv_alg1HiddenNeuron (x₀ X : ℝ) (N : ℕ) (k : Fin N) (x : ℝ) :
    deriv (alg1HiddenNeuron x₀ X N k) x =
      deriv Real.sigmoid (x - gridPoint x₀ (gridStep x₀ X N) (k.val + 1)) :=
  (hasDerivAt_alg1HiddenNeuron x₀ X N k x).deriv

/-- The derivative of `alg1HiddenNeuron` is bounded above everywhere by `1 / 4`. -/
theorem deriv_alg1HiddenNeuron_le_quarter (x₀ X : ℝ) (N : ℕ) (k : Fin N) (x : ℝ) :
    deriv (alg1HiddenNeuron x₀ X N k) x ≤ 1 / 4 := by
  rw [deriv_alg1HiddenNeuron]
  exact Real.deriv_sigmoid_le_quarter _

/-- The derivative of `alg1HiddenNeuron` equals `1 / 4` iff `x = x_{k+1}`. -/
theorem deriv_alg1HiddenNeuron_eq_quarter_iff (x₀ X : ℝ) (N : ℕ) (k : Fin N) {x : ℝ} :
    deriv (alg1HiddenNeuron x₀ X N k) x = 1 / 4 ↔
      x = gridPoint x₀ (gridStep x₀ X N) (k.val + 1) := by
  rw [deriv_alg1HiddenNeuron, Real.deriv_sigmoid_eq_quarter_iff, sub_eq_zero]

/-- **Suggestion 2 Peak-Response Theorem**: the derivative of the `k`-th hidden neuron in
Algorithm 1 attains its global maximum on `ℝ` if and only if `x` equals the cell endpoint
`gridPoint x₀ (gridStep x₀ X N) (k.val + 1)`. -/
theorem isMaxOn_deriv_alg1HiddenNeuron_univ_iff (x₀ X : ℝ) (N : ℕ) (k : Fin N) {x : ℝ} :
    IsMaxOn (deriv (alg1HiddenNeuron x₀ X N k)) Set.univ x ↔
      x = gridPoint x₀ (gridStep x₀ X N) (k.val + 1) := by
  let c := gridPoint x₀ (gridStep x₀ X N) (k.val + 1)
  have hc_val : deriv (alg1HiddenNeuron x₀ X N k) c = 1 / 4 := by
    rw [deriv_alg1HiddenNeuron, sub_self, Real.deriv_sigmoid_zero]
  constructor
  · intro hmax
    have hge : 1 / 4 ≤ deriv (alg1HiddenNeuron x₀ X N k) x := by
      rw [← hc_val]; exact hmax (Set.mem_univ c)
    exact (deriv_alg1HiddenNeuron_eq_quarter_iff x₀ X N k).mp
      (le_antisymm (deriv_alg1HiddenNeuron_le_quarter x₀ X N k x) hge)
  · rintro rfl y _
    rw [hc_val]
    exact deriv_alg1HiddenNeuron_le_quarter x₀ X N k y

/-- Specialization of `isMaxOn_deriv_alg1HiddenNeuron_univ_iff` to `[0, X]`: the `k`-th hidden
neuron's derivative peaks uniquely at `(k + 1) * (X / N)`. -/
theorem isMaxOn_deriv_alg1HiddenNeuron_zero_left_iff (X : ℝ) (N : ℕ) (k : Fin N) {x : ℝ} :
    IsMaxOn (deriv (alg1HiddenNeuron 0 X N k)) Set.univ x ↔
      x = ((k.val : ℝ) + 1) * (X / (N : ℝ)) := by
  rw [isMaxOn_deriv_alg1HiddenNeuron_univ_iff, gridPoint_def, gridStep_zero_left, zero_add]
  push_cast; rfl

/-- Glorot uniform half-width `√(6 / (N + 1))` for a scalar readout layer of fan-in `N` and
fan-out `1`. -/
@[expose] noncomputable def glorotHalfWidth (N : ℕ) : ℝ :=
  Real.sqrt (6 / ((N : ℝ) + 1))

lemma glorotHalfWidth_def (N : ℕ) : glorotHalfWidth N = Real.sqrt (6 / ((N : ℝ) + 1)) := rfl

/-- Glorot target variance `2 / (N + 1)` for fan-in `N` and fan-out `1`. -/
@[expose] noncomputable def glorotVariance (N : ℕ) : ℝ :=
  2 / ((N : ℝ) + 1)

lemma glorotVariance_def (N : ℕ) : glorotVariance N = 2 / ((N : ℝ) + 1) := rfl

/-- `glorotHalfWidth N` is strictly positive for every `N : ℕ`. -/
theorem glorotHalfWidth_pos (N : ℕ) : 0 < glorotHalfWidth N := by
  rw [glorotHalfWidth_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- `glorotVariance N` is strictly positive for every `N : ℕ`. -/
theorem glorotVariance_pos (N : ℕ) : 0 < glorotVariance N := by
  rw [glorotVariance_def]; positivity

/-- Exact algebraic relation `glorotHalfWidth N ^ 2 = 3 * glorotVariance N`. -/
theorem glorotHalfWidth_sq (N : ℕ) : glorotHalfWidth N ^ 2 = 3 * glorotVariance N := by
  rw [glorotHalfWidth_def, glorotVariance_def, Real.sq_sqrt (by positivity)]; ring

/-- The uniform Glorot density `(2 * glorotHalfWidth N)⁻¹` integrates to `1` over
`[-glorotHalfWidth N, glorotHalfWidth N]`. -/
theorem integral_glorotUniform_density (N : ℕ) :
    (∫ _w in -glorotHalfWidth N..glorotHalfWidth N, (2 * glorotHalfWidth N)⁻¹) = 1 := by
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have hL : glorotHalfWidth N ≠ 0 := (glorotHalfWidth_pos N).ne'
  field_simp [hL]; ring

/-- The uniform Glorot distribution on `[-glorotHalfWidth N, glorotHalfWidth N]` has mean `0`. -/
theorem integral_glorotUniform_mean (N : ℕ) :
    (∫ w in -glorotHalfWidth N..glorotHalfWidth N, w / (2 * glorotHalfWidth N)) = 0 := by
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const, integral_id]; ring

/-- The uniform Glorot distribution on `[-glorotHalfWidth N, glorotHalfWidth N]` has exact second
moment (variance) `glorotVariance N = 2 / (N + 1)`. -/
theorem integral_glorotUniform_variance (N : ℕ) :
    (∫ w in -glorotHalfWidth N..glorotHalfWidth N, w ^ 2 / (2 * glorotHalfWidth N)) =
      glorotVariance N := by
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const, integral_pow]
  have hL : glorotHalfWidth N ≠ 0 := (glorotHalfWidth_pos N).ne'
  have hsq := glorotHalfWidth_sq N
  field_simp [hL]
  norm_num
  linear_combination 2 * glorotHalfWidth N * hsq

/-- Exact initial-condition offset of `alg1Init` at `x = x₀`: because `b2 = u0` does not subtract
the hidden-layer tail values at `x₀`, `(alg1Init x₀ X N w2 u0).eval x₀ - u0` equals
`∑ k : Fin N, w2 k * Real.sigmoid (-(((k : ℝ) + 1) * gridStep x₀ X N))`. -/
theorem alg1Init_eval_init_sub (x₀ X : ℝ) (N : ℕ) (w2 : Fin N → ℝ) (u0 : ℝ) :
    (alg1Init x₀ X N w2 u0).eval x₀ - u0 =
      ∑ k : Fin N, w2 k * Real.sigmoid (-(((k.val : ℝ) + 1) * gridStep x₀ X N)) := by
  rw [SingleHiddenPINN.eval_def]
  simp only [alg1Init_w1, alg1Init_b1, alg1Init_w2, alg1Init_b2, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  rw [gridPoint_def]; push_cast; ring

@[simp, grind =]
theorem alg1Init_eval_init_zero_w2 (x₀ X : ℝ) (N : ℕ) (u0 : ℝ) :
    (alg1Init x₀ X N 0 u0).eval x₀ = u0 := by
  have h := alg1Init_eval_init_sub x₀ X N 0 u0
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h
  linarith

end Algorithm1

/-! ### 3. Suggestion 3 & Algorithm 2: Resonant Sigmoid Derivative and Deterministic Weights -/

section Algorithm2

/-- Resonant single-neuron derivative approximation `(Δζ / (2 * Δx)) * w2_m` keeping only the peak
`k = m` term (`σ'(0) = 1 / 4`) in the cell-boundary derivative sum. -/
@[expose] noncomputable def resonantDerivTerm (Δx Δζ w2_m : ℝ) : ℝ :=
  (Δζ / (2 * Δx)) * w2_m

lemma resonantDerivTerm_def (Δx Δζ w2_m : ℝ) :
    resonantDerivTerm Δx Δζ w2_m = (Δζ / (2 * Δx)) * w2_m := rfl

/-- **Cell-Boundary Derivative Formula**: for any `SingleHiddenPINN N` with scaled hidden weights
`2 * Δζ / Δx` and cell-endpoint biases `-(2 * Δζ / Δx) * x_{k+1}` (`Δx ≠ 0`), its derivative at
node `x_{m+1} = gridPoint x₀ Δx (m + 1)` depends only on the dimensionless index differences
`2 * Δζ * (m - k)`. -/
theorem deriv_eval_at_gridPoint_succ {N : ℕ} (θ : SingleHiddenPINN N) {x₀ Δx Δζ : ℝ}
    (hΔx : Δx ≠ 0) (hw1 : ∀ k : Fin N, θ.w1 k = 2 * Δζ / Δx)
    (hb1 : ∀ k : Fin N, θ.b1 k = -(2 * Δζ / Δx) * gridPoint x₀ Δx (k.val + 1)) (m : Fin N) :
    deriv θ.eval (gridPoint x₀ Δx (m.val + 1)) =
      ∑ k : Fin N, (2 * Δζ / Δx) * θ.w2 k *
        deriv Real.sigmoid (2 * Δζ * ((m.val : ℝ) - (k.val : ℝ))) := by
  rw [SingleHiddenPINN.deriv_eval]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hw1 k, hb1 k]
  have harg : (2 * Δζ / Δx) * gridPoint x₀ Δx (m.val + 1) +
      -(2 * Δζ / Δx) * gridPoint x₀ Δx (k.val + 1) =
      2 * Δζ * ((m.val : ℝ) - (k.val : ℝ)) := by
    rw [gridPoint_def, gridPoint_def]; push_cast; field_simp [hΔx]; ring
  rw [harg]; ring

/-- **Diagonal / Off-Diagonal Derivative Decomposition**: at cell boundary `x_{m+1}`, `deriv θ.eval`
splits into the resonant diagonal term `resonantDerivTerm Δx Δζ (θ.w2 m)` plus the off-diagonal
neighbor-neuron crosstalk sum over `k ≠ m`. -/
theorem deriv_eval_eq_resonant_add_offDiag {N : ℕ} (θ : SingleHiddenPINN N) {x₀ Δx Δζ : ℝ}
    (hΔx : Δx ≠ 0) (hw1 : ∀ k : Fin N, θ.w1 k = 2 * Δζ / Δx)
    (hb1 : ∀ k : Fin N, θ.b1 k = -(2 * Δζ / Δx) * gridPoint x₀ Δx (k.val + 1)) (m : Fin N) :
    deriv θ.eval (gridPoint x₀ Δx (m.val + 1)) =
      resonantDerivTerm Δx Δζ (θ.w2 m) +
        ∑ k ∈ Finset.univ.erase m, (2 * Δζ / Δx) * θ.w2 k *
          deriv Real.sigmoid (2 * Δζ * ((m.val : ℝ) - (k.val : ℝ))) := by
  rw [deriv_eval_at_gridPoint_succ θ hΔx hw1 hb1 m,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m), resonantDerivTerm_def]
  congr 1
  rw [sub_self, mul_zero, Real.deriv_sigmoid_zero]
  ring

private lemma sum_range_geom_mul_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∑ j ∈ Finset.range N, r * r ^ j) ≤ r / (1 - r) := by
  rw [← Finset.mul_sum, geom_sum_eq hr1.ne]
  have hden : 0 < 1 - r := sub_pos.mpr hr1
  have hle : (r ^ N - 1) / (r - 1) ≤ 1 / (1 - r) := by
    rw [show (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) by
      have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne
      field_simp [hne, hden.ne']; ring]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 N]) hden.le
  exact (mul_le_mul_of_nonneg_left hle hr0).trans_eq (mul_one_div r (1 - r))

/-- **Quantitative Exponential Tail Bound on Neighbor-Neuron Crosstalk**: for `0 < Δx`, `0 < Δζ`,
and output weights bounded by `|θ.w2 k| ≤ M` (`0 ≤ M`), the discrepancy between the exact PINN
derivative at `x_{m+1}` and the single-neuron resonant approximation `resonantDerivTerm` decays
exponentially in `Δζ`:
`|deriv θ.eval x_{m+1} - resonantDerivTerm Δx Δζ (θ.w2 m)| ≤
(4 * Δζ / Δx) * M * (exp (-2 * Δζ) / (1 - exp (-2 * Δζ)))`. -/
theorem abs_deriv_eval_sub_resonantDerivTerm_le {N : ℕ} (θ : SingleHiddenPINN N)
    {x₀ Δx Δζ M : ℝ} (hΔx : 0 < Δx) (hΔζ : 0 < Δζ) (hM : 0 ≤ M)
    (hw1 : ∀ k : Fin N, θ.w1 k = 2 * Δζ / Δx)
    (hb1 : ∀ k : Fin N, θ.b1 k = -(2 * Δζ / Δx) * gridPoint x₀ Δx (k.val + 1))
    (hw2 : ∀ k : Fin N, |θ.w2 k| ≤ M) (m : Fin N) :
    |deriv θ.eval (gridPoint x₀ Δx (m.val + 1)) - resonantDerivTerm Δx Δζ (θ.w2 m)| ≤
      (4 * Δζ / Δx) * M * (Real.exp (-2 * Δζ) / (1 - Real.exp (-2 * Δζ))) := by
  rw [deriv_eval_eq_resonant_add_offDiag θ hΔx.ne' hw1 hb1 m, add_sub_cancel_left]
  let r : ℝ := Real.exp (-2 * Δζ)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hcoef : 0 ≤ (2 * Δζ / Δx) * M := by positivity
  -- Bound each off-diagonal summand by `(2 * Δζ / Δx) * M * exp (-|2 * Δζ * (m - k)|)`.
  have hterm : ∀ k ∈ Finset.univ.erase m,
      |(2 * Δζ / Δx) * θ.w2 k * deriv Real.sigmoid (2 * Δζ * ((m.val : ℝ) - (k.val : ℝ)))| ≤
        (2 * Δζ / Δx) * M * Real.exp (-|2 * Δζ * ((m.val : ℝ) - (k.val : ℝ))|) := fun k _ ↦ by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Δζ / Δx),
      abs_of_pos (Real.deriv_sigmoid_pos _)]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (hw2 k) (by positivity))
      (Real.deriv_sigmoid_le_exp_neg_abs _)
      (Real.deriv_sigmoid_pos _).le hcoef
  -- Bound `∑ k ∈ erase m, exp (-|2 * Δζ * (m - k)|)` by `2 * (r / (1 - r))`.
  let leftSet : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ k.val < m.val
  let rightSet : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ m.val < k.val
  have hunion : Finset.univ.erase m = leftSet ∪ rightSet := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_union, leftSet,
      rightSet, Finset.mem_filter]
    exact ⟨fun h ↦ lt_or_gt_of_ne (Fin.val_ne_of_ne h), fun h heq ↦ by subst heq; omega⟩
  have hdisj : Disjoint leftSet rightSet := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [leftSet, rightSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
    omega
  have hleft_sum : (∑ k ∈ leftSet, Real.exp (-|2 * Δζ * ((m.val : ℝ) - (k.val : ℝ))|)) ≤
      r / (1 - r) := by
    let idxL : Fin N → ℕ := fun k ↦ m.val - 1 - k.val
    have hinjL : Set.InjOn idxL leftSet := fun k₁ hk₁ k₂ hk₂ heq ↦ by
      simp only [Finset.mem_coe, leftSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      dsimp [idxL] at heq
      exact Fin.ext (by omega)
    have hvalL : ∀ k ∈ leftSet,
        Real.exp (-|2 * Δζ * ((m.val : ℝ) - (k.val : ℝ))|) = r * r ^ idxL k := fun k hk ↦ by
      simp only [leftSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hdiff : (m.val : ℝ) - (k.val : ℝ) = (idxL k : ℝ) + 1 := by
        have hnat : m.val - 1 - k.val + 1 + k.val = m.val := by omega
        have hcast : ((m.val - 1 - k.val + 1 + k.val : ℕ) : ℝ) = (m.val : ℝ) := by
          exact_mod_cast hnat
        push_cast at hcast
        dsimp [idxL]; linarith
      rw [hdiff, abs_of_pos (by positivity)]
      dsimp [r]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    calc
      (∑ k ∈ leftSet, Real.exp (-|2 * Δζ * ((m.val : ℝ) - (k.val : ℝ))|))
      _ = ∑ k ∈ leftSet, r * r ^ idxL k := Finset.sum_congr rfl hvalL
      _ = ∑ j ∈ leftSet.image idxL, r * r ^ j :=
        (Finset.sum_image (f := fun j ↦ r * r ^ j) hinjL).symm
      _ ≤ ∑ j ∈ Finset.range N, r * r ^ j := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun _ _ _ ↦ by positivity)
        rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
        simp only [leftSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [Finset.mem_range, idxL]
        have hm := m.isLt; omega
      _ ≤ r / (1 - r) := sum_range_geom_mul_le hr0 hr1 N
  have hright_sum : (∑ k ∈ rightSet, Real.exp (-|2 * Δζ * ((m.val : ℝ) - (k.val : ℝ))|)) ≤
      r / (1 - r) := by
    let idxR : Fin N → ℕ := fun k ↦ k.val - m.val - 1
    have hinjR : Set.InjOn idxR rightSet := fun k₁ hk₁ k₂ hk₂ heq ↦ by
      simp only [Finset.mem_coe, rightSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      dsimp [idxR] at heq
      exact Fin.ext (by omega)
    have hvalR : ∀ k ∈ rightSet,
        Real.exp (-|2 * Δζ * ((m.val : ℝ) - (k.val : ℝ))|) = r * r ^ idxR k := fun k hk ↦ by
      simp only [rightSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hdiff : (m.val : ℝ) - (k.val : ℝ) = -((idxR k : ℝ) + 1) := by
        have hnat : k.val - m.val - 1 + 1 + m.val = k.val := by omega
        have hcast : ((k.val - m.val - 1 + 1 + m.val : ℕ) : ℝ) = (k.val : ℝ) := by
          exact_mod_cast hnat
        push_cast at hcast
        dsimp [idxR]; linarith
      rw [hdiff, mul_neg, abs_neg, abs_of_pos (by positivity)]
      dsimp [r]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    calc
      (∑ k ∈ rightSet, Real.exp (-|2 * Δζ * ((m.val : ℝ) - (k.val : ℝ))|))
      _ = ∑ k ∈ rightSet, r * r ^ idxR k := Finset.sum_congr rfl hvalR
      _ = ∑ j ∈ rightSet.image idxR, r * r ^ j :=
        (Finset.sum_image (f := fun j ↦ r * r ^ j) hinjR).symm
      _ ≤ ∑ j ∈ Finset.range N, r * r ^ j := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun _ _ _ ↦ by positivity)
        rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
        simp only [rightSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [Finset.mem_range, idxR]
        have hklt := k.isLt; omega
      _ ≤ r / (1 - r) := sum_range_geom_mul_le hr0 hr1 N
  calc
    |∑ k ∈ Finset.univ.erase m, (2 * Δζ / Δx) * θ.w2 k *
        deriv Real.sigmoid (2 * Δζ * ((m.val : ℝ) - (k.val : ℝ)))|
    _ ≤ ∑ k ∈ Finset.univ.erase m,
          |(2 * Δζ / Δx) * θ.w2 k *
            deriv Real.sigmoid (2 * Δζ * ((m.val : ℝ) - (k.val : ℝ)))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.univ.erase m,
          (2 * Δζ / Δx) * M * Real.exp (-|2 * Δζ * ((m.val : ℝ) - (k.val : ℝ))|) :=
      Finset.sum_le_sum hterm
    _ = (2 * Δζ / Δx) * M *
          ∑ k ∈ Finset.univ.erase m, Real.exp (-|2 * Δζ * ((m.val : ℝ) - (k.val : ℝ))|) := by
      rw [← Finset.mul_sum]
    _ = (2 * Δζ / Δx) * M *
          ((∑ k ∈ leftSet, Real.exp (-|2 * Δζ * ((m.val : ℝ) - (k.val : ℝ))|)) +
            ∑ k ∈ rightSet, Real.exp (-|2 * Δζ * ((m.val : ℝ) - (k.val : ℝ))|)) := by
      rw [hunion, Finset.sum_union hdisj]
    _ ≤ (2 * Δζ / Δx) * M * (r / (1 - r) + r / (1 - r)) :=
      mul_le_mul_of_nonneg_left (add_le_add hleft_sum hright_sum) hcoef
    _ = (4 * Δζ / Δx) * M * (r / (1 - r)) := by ring

/-- Strict positivity of `gridStep x₀ X N` when `x₀ < X` and `0 < N`. -/
theorem gridStep_pos {x₀ X : ℝ} {N : ℕ} (hx : x₀ < X) (hN : 0 < N) :
    0 < gridStep x₀ X N := by
  rw [gridStep_def]
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  exact div_pos (sub_pos.mpr hx) hN_real

/-- **Algorithm 2 Exact Resonant Slope Matching**: for `x₀ < X`, `0 < N`, and `Δζ ≠ 0`, the
resonant single-neuron derivative term of `alg2InitComponent` at cell `m` matches the negative
Euler slope `-N_op g x_{m+1} l` of the ODE system exactly. -/
theorem resonantDerivTerm_alg2InitComponent_eq {n N : ℕ} {x₀ X Δζ : ℝ} (hx : x₀ < X)
    (hN : 0 < N) (hΔζ : Δζ ≠ 0)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (l : Fin n) (m : Fin N) :
    resonantDerivTerm (gridStep x₀ X N) Δζ ((alg2InitComponent x₀ X Δζ N N_op g l).w2 m) =
      -N_op g (gridPoint x₀ (gridStep x₀ X N) (m.val + 1)) l := by
  have hΔx : gridStep x₀ X N ≠ 0 := (gridStep_pos hx hN).ne'
  rw [resonantDerivTerm_def, alg2InitComponent_w2]
  field_simp [hΔx, hΔζ]

/-- When `N_op g x l = 0` along the collocation grid, `alg2InitComponent` evaluates identically to
the constant initial state `g l` everywhere on `ℝ`. -/
theorem alg2InitComponent_eval_eq_init_of_op_zero {n N : ℕ} (x₀ X Δζ : ℝ)
    {N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n)} {l : Fin n}
    (hz : ∀ k : Fin N, N_op g (gridPoint x₀ (gridStep x₀ X N) (k.val + 1)) l = 0) (x : ℝ) :
    (alg2InitComponent x₀ X Δζ N N_op g l).eval x = g l := by
  rw [SingleHiddenPINN.eval_def, alg2InitComponent_b2]
  have hsum : (∑ k : Fin N, (alg2InitComponent x₀ X Δζ N N_op g l).w2 k *
      Real.sigmoid ((alg2InitComponent x₀ X Δζ N N_op g l).w1 k * x +
        (alg2InitComponent x₀ X Δζ N N_op g l).b1 k)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [alg2InitComponent_w2, hz k]; simp
  rw [hsum, zero_add]

/-- For the zero operator `N_op = 0`, `alg2InitSystem` produces the exact constant solution `g`
with identically zero residual on `[x₀, X]`. -/
theorem isODESolutionOn_alg2InitSystem_zero_op {n N : ℕ} (x₀ X Δζ : ℝ)
    (g : EuclideanSpace ℝ (Fin n)) :
    IsODESolutionOn (fun _ _ ↦ 0) x₀ X g
      (evalSystem (alg2InitSystem x₀ X Δζ N (fun _ _ ↦ 0) g)) := by
  have heval : evalSystem (alg2InitSystem x₀ X Δζ N (fun _ _ ↦ 0) g) = fun _ ↦ g := by
    ext x l
    rw [evalSystem_apply, alg2InitSystem_apply,
      alg2InitComponent_eval_eq_init_of_op_zero x₀ X Δζ (fun _ ↦ rfl)]
  rw [heval, isODESolutionOn_iff]
  exact ⟨rfl, fun x _ ↦ by simpa using hasDerivAt_const x g⟩

/-- Exact initial-condition defect of `alg2InitComponent` at `x = x₀` whenever
`gridStep x₀ X N ≠ 0`: `(alg2InitComponent ...).eval x₀ - g l` equals
`∑ k : Fin N, w2 k * Real.sigmoid (-2 * (k + 1) * Δζ)`. -/
theorem alg2InitComponent_eval_init_sub {n N : ℕ} {x₀ X : ℝ} (hstep : gridStep x₀ X N ≠ 0)
    (Δζ : ℝ) (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (l : Fin n) :
    (alg2InitComponent x₀ X Δζ N N_op g l).eval x₀ - g l =
      ∑ k : Fin N, (alg2InitComponent x₀ X Δζ N N_op g l).w2 k *
        Real.sigmoid (-2 * ((k.val : ℝ) + 1) * Δζ) := by
  rw [SingleHiddenPINN.eval_def, alg2InitComponent_b2, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [alg2InitComponent_preact]
  congr 2
  rw [gridPoint_def]; push_cast; field_simp [hstep]; ring

end Algorithm2

/-! ### 4. Intended-Domain Benchmark Instantiations (Examples 1–4) -/

section BenchmarkInstantiations

/-- Algorithm 2 deterministic initialization for the unit-parameter **Harmonic Oscillator**
(`k = 1, m = 1`, `x₀ = 0, T = 100, Δζ = 7 / 10, N = 128`, initial state `(1, 0)`). -/
@[expose] noncomputable def harmonicAlg2Init : SystemPINN 2 128 :=
  alg2InitSystem 0 100 (7 / 10) 128 (harmonicOp 1 1) (vec2 1 0)

lemma harmonicAlg2Init_def :
    harmonicAlg2Init = alg2InitSystem 0 100 (7 / 10) 128 (harmonicOp 1 1) (vec2 1 0) := rfl

/-- In `harmonicAlg2Init`, component `0` (`u₁`, displacement) has vanishing initial Euler slope
(`u₂(0) = 0`), so every output weight `w2 k` vanishes and `(harmonicAlg2Init 0).eval` starts at the
exact constant `1`. -/
theorem harmonicAlg2Init_first_eval (t : ℝ) : (harmonicAlg2Init 0).eval t = 1 := by
  rw [harmonicAlg2Init_def, alg2InitSystem_apply,
    alg2InitComponent_eval_eq_init_of_op_zero 0 100 (7 / 10)]
  · simp
  · intro _
    simp [harmonicOp_apply]

/-- Closed-form negative output weights `-125 / 56 < 0` on component `1` (`u₂`, velocity) of
`harmonicAlg2Init`. -/
theorem harmonicAlg2Init_second_w2 (k : Fin 128) :
    (harmonicAlg2Init 1).w2 k = -125 / 56 := by
  rw [harmonicAlg2Init_def, alg2InitSystem_apply, alg2InitComponent_w2]
  simp only [gridStep_zero_left, harmonicOp_apply, vec2_zero, vec2_one]
  norm_num

/-- Component `1` (`u₂`, velocity) of `harmonicAlg2Init` has strictly negative derivative everywhere
on `ℝ` and is strictly decreasing (`StrictAnti`), matching the initial downward acceleration of
`-sin t` on `[0, 100]`. -/
theorem harmonicAlg2Init_second_strictAnti :
    (∀ t : ℝ, deriv (harmonicAlg2Init 1).eval t < 0) ∧ StrictAnti (harmonicAlg2Init 1).eval := by
  have hd_neg : ∀ t : ℝ, deriv (harmonicAlg2Init 1).eval t < 0 := fun t ↦ by
    rw [SingleHiddenPINN.deriv_eval]
    refine Finset.sum_neg (fun k _ ↦ ?_) Finset.univ_nonempty
    rw [harmonicAlg2Init_second_w2 k]
    have hw1 : (harmonicAlg2Init 1).w1 k = 224 / 125 := by
      rw [harmonicAlg2Init_def, alg2InitSystem_apply, alg2InitComponent_w1, gridStep_zero_left]
      norm_num
    rw [hw1]
    have hpos := Real.deriv_sigmoid_pos
      ((224 / 125 : ℝ) * t + (harmonicAlg2Init 1).b1 k)
    linarith
  exact ⟨hd_neg, strictAnti_of_deriv_neg hd_neg⟩

/-- One-component Euclidean wrapper of `chargedSphereOp` (`du/dr + 1/r² = 0`) for
`alg2InitSystem`. -/
@[expose] noncomputable def chargedSphereVecOp :
    EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
  fun u r ↦ WithLp.toLp 2 ![chargedSphereOp (u 0) r]

@[simp, grind =]
lemma chargedSphereVecOp_zero (u : EuclideanSpace ℝ (Fin 1)) (r : ℝ) :
    chargedSphereVecOp u r 0 = 1 / r ^ 2 := rfl

/-- Algorithm 2 deterministic initialization for the **Charged Sphere** potential benchmark
(`a = 1 / 100, R = 10, Δζ = 1, N = 128`, initial potential `u(a) = 100`). -/
@[expose] noncomputable def chargedSphereAlg2Init : SystemPINN 1 128 :=
  alg2InitSystem (1 / 100) 10 1 128 chargedSphereVecOp (WithLp.toLp 2 ![100])

lemma chargedSphereAlg2Init_def :
    chargedSphereAlg2Init =
      alg2InitSystem (1 / 100) 10 1 128 chargedSphereVecOp (WithLp.toLp 2 ![100]) := rfl

/-- Every output weight of `chargedSphereAlg2Init` is strictly negative, and the initialized radial
potential `(chargedSphereAlg2Init 0).eval` has strictly negative derivative everywhere and is
strictly decreasing (`StrictAnti`), matching the Coulomb decay `1 / r` on `[1 / 100, 10]`. -/
theorem chargedSphereAlg2Init_strictAnti :
    (∀ k : Fin 128, (chargedSphereAlg2Init 0).w2 k < 0) ∧
      (∀ r : ℝ, deriv (chargedSphereAlg2Init 0).eval r < 0) ∧
      StrictAnti (chargedSphereAlg2Init 0).eval := by
  have hstep : 0 < gridStep (1 / 100) 10 128 :=
    gridStep_pos (by norm_num) (by norm_num)
  have hw2_neg : ∀ k : Fin 128, (chargedSphereAlg2Init 0).w2 k < 0 := fun k ↦ by
    rw [chargedSphereAlg2Init_def, alg2InitSystem_apply, alg2InitComponent_w2,
      chargedSphereVecOp_zero, div_one]
    have hr_pos : 0 < gridPoint (1 / 100) (gridStep (1 / 100) 10 128) (k.val + 1) := by
      rw [gridPoint_def]
      have hk_nonneg : (0 : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hinv_pos : 0 < 1 / gridPoint (1 / 100) (gridStep (1 / 100) 10 128) (k.val + 1) ^ 2 :=
      one_div_pos.mpr (sq_pos_of_pos hr_pos)
    nlinarith
  have hw1_pos : ∀ k : Fin 128, 0 < (chargedSphereAlg2Init 0).w1 k := fun k ↦ by
    rw [chargedSphereAlg2Init_def, alg2InitSystem_apply, alg2InitComponent_w1]
    exact div_pos (by norm_num) hstep
  have hd_neg : ∀ r : ℝ, deriv (chargedSphereAlg2Init 0).eval r < 0 := fun r ↦ by
    rw [SingleHiddenPINN.deriv_eval]
    refine Finset.sum_neg (fun k _ ↦ ?_) Finset.univ_nonempty
    have hprod_neg : (chargedSphereAlg2Init 0).w2 k * (chargedSphereAlg2Init 0).w1 k < 0 :=
      mul_neg_of_neg_of_pos (hw2_neg k) (hw1_pos k)
    exact mul_neg_of_neg_of_pos hprod_neg (Real.deriv_sigmoid_pos _)
  exact ⟨hw2_neg, hd_neg, strictAnti_of_deriv_neg hd_neg⟩

end BenchmarkInstantiations

end Papers.arxiv_2412_19235
