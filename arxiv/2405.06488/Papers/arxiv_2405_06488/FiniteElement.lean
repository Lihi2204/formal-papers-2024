module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Novo, Eduardo Terrés, "Can Neural
   Networks learn Finite Elements?", arXiv:2405.06488 (v2), https://arxiv.org/abs/2405.06488.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import Papers.arxiv_2405_06488.ModelProblem
public import Papers.arxiv_2405_06488.ReLUNetwork

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous

/-!
# Linear Finite Element Method on the Unit Interval

This module formalizes the conforming linear finite element space `V_h ⊂ H_0^1(0, 1)` and the
standard Galerkin finite element approximation `u_h` with tridiagonal assembly for the steady
one-dimensional convection–diffusion model problem from Novo and Terrés (`arXiv:2405.06488v2`), in
standard Lean axioms.

## Index Convention for Interior Nodes

For `N > 0` and a strict subdivision `0 = x_0 < x_1 < ... < x_N = 1` (`x : Fin (N + 1) → ℝ`), the
`N - 1` interior nodes `x_1, ..., x_{N-1}` are indexed 0-based by `i : Fin (N - 1)`:
- `i : Fin (N - 1)` represents the `1`-based interior index `i + 1 ∈ {1, ..., N - 1}`;
- the adjacent nodes are `x_{i-1} = x ⟨i.val, _⟩`, `x_i = x ⟨i.val + 1, _⟩`, and
  `x_{i+1} = x ⟨i.val + 2, _⟩`, with cell lengths `h_{i-1} = meshStep x ⟨i.val, _⟩` and
  `h_i = meshStep x ⟨i.val + 1, _⟩`.

## Main declarations

- **Sobolev lifting & intrinsic space `V_h`**: `nodalHatH10`, `nodalHatExpansionH10`,
  `feSubspace`, `feBasis`, `feSubspace_eq_span_nodalHatH10`, `finrank_feSubspace`.
- **Standard Galerkin FEM**: `IsGalerkinFESolution`, `existsUnique_isGalerkinFESolution`,
  `galerkinFESolution`, `galerkinCoeffVec`, `galerkinFEFun`, `stiffnessMatrix`, `convectionMatrix`,
  `systemMatrix`, `loadVector`, `isGalerkinFESolution_nodalHatExpansionH10_iff`,
  `systemMatrix_mulVec_galerkinCoeffVec`, `existsUnique_mulVec_systemMatrix_eq_loadVector`.

## Source correspondence

From `NN_fem_v_final_3.tex` (`arXiv:2405.06488v2`):
- Partition `\eqref{partition}` and space `V_h` (lines 121–127, 270): `feSubspace`, `nodalHatH10`,
  `nodalHatExpansionH10`, `feBasis`, `finrank_feSubspace`.
- Galerkin FEM `\eqref{eq_gal}` and linear system `\eqref{coef}` (lines 127–146):
  `IsGalerkinFESolution`, `galerkinFESolution`, `galerkinCoeffVec`, `galerkinFEFun`,
  `stiffnessMatrix`, `convectionMatrix`, `systemMatrix`, `loadVector`,
  `systemMatrix_mulVec_galerkinCoeffVec`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06488

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal NNReal Gradient InnerProductSpace Topology Matrix

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace

local instance instIsFiniteMeasureRestrictUnitOpenIntervalFE :
    IsFiniteMeasure (volume.restrict (unitOpenInterval : Set ℝ)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

/-! ### 1. Lifting Interior Hat Basis Functions to `H_0^1(0, 1)` and Intrinsic Space `V_h` -/

section HatLift

private lemma ae_mem_iUnion_Ioo_of_subdivision {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) :
    ∀ᵐ t ∂(volume.restrict (unitOpenInterval : Set ℝ)),
      ∃ k : Fin N, t ∈ Ioo (x k.castSucc) (x k.succ) := by
  have hnull : volume (Set.range x) = 0 := (Set.finite_range x).measure_zero volume
  have hae_not : ∀ᵐ t ∂(volume.restrict (unitOpenInterval : Set ℝ)), t ∉ Set.range x :=
    ae_restrict_of_ae (ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hnull))
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_not] with t ht ht_range
  have htIoc : t ∈ Ioc 0 1 := Ioo_subset_Ioc_self ht
  rw [← hx.isIntervalSubdivision.iUnion_Ioc_castSucc_succ, mem_iUnion] at htIoc
  obtain ⟨k, hk⟩ := htIoc
  refine ⟨k, hk.1, lt_of_le_of_ne hk.2 fun hEq ↦ ht_range ⟨k.succ, hEq.symm⟩⟩

private lemma lipschitzWith_nodalHatFun {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (i : Fin (N - 1)) :
    ∃ K : ℝ≥0, LipschitzWith K (nodalHatFun hN x i) := by
  let h0 := meshStep x ⟨i.val, by omega⟩
  let h1 := meshStep x ⟨i.val + 1, by omega⟩
  have hh0 : 0 < h0 := meshStep_pos hx _
  have hh1 : 0 < h1 := meshStep_pos hx _
  let K0 : ℝ≥0 := ⟨1 / h0, by positivity⟩
  let K1 : ℝ≥0 := ⟨1 / h1, by positivity⟩
  refine ⟨K0 + (K0 + K1) + K1, ?_⟩
  have hfun : nodalHatFun hN x i = fun t : ℝ ↦
      NeuralNetwork.relu ((t - x ⟨i.val, by omega⟩) / h0) -
        NeuralNetwork.relu ((t - x ⟨i.val + 1, by omega⟩) * (1 / h0 + 1 / h1)) +
        NeuralNetwork.relu ((t - x ⟨i.val + 2, by omega⟩) / h1) := by
    ext t
    exact nodalHatFun_eq_relu_sum hN hx i t
  rw [hfun]
  have hL0 : LipschitzWith K0
      (fun t : ℝ ↦ NeuralNetwork.relu ((t - x ⟨i.val, by omega⟩) / h0)) := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    have hrelu := NeuralNetwork.lipschitzWith_relu.dist_le_mul
      ((a - x ⟨i.val, by omega⟩) / h0) ((b - x ⟨i.val, by omega⟩) / h0)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hrelu
    refine hrelu.trans_eq ?_
    rw [show (a - x ⟨i.val, by omega⟩) / h0 - (b - x ⟨i.val, by omega⟩) / h0 =
      (1 / h0) * (a - b) by ring, abs_mul, abs_of_pos (one_div_pos.mpr hh0)]
    rfl
  have hL1 : LipschitzWith (K0 + K1)
      (fun t : ℝ ↦ NeuralNetwork.relu ((t - x ⟨i.val + 1, by omega⟩) * (1 / h0 + 1 / h1))) := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    have hrelu := NeuralNetwork.lipschitzWith_relu.dist_le_mul
      ((a - x ⟨i.val + 1, by omega⟩) * (1 / h0 + 1 / h1))
      ((b - x ⟨i.val + 1, by omega⟩) * (1 / h0 + 1 / h1))
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hrelu
    refine hrelu.trans_eq ?_
    rw [show (a - x ⟨i.val + 1, by omega⟩) * (1 / h0 + 1 / h1) -
      (b - x ⟨i.val + 1, by omega⟩) * (1 / h0 + 1 / h1) =
      (1 / h0 + 1 / h1) * (a - b) by ring, abs_mul,
      abs_of_pos (add_pos (one_div_pos.mpr hh0) (one_div_pos.mpr hh1))]
    rfl
  have hL2 : LipschitzWith K1
      (fun t : ℝ ↦ NeuralNetwork.relu ((t - x ⟨i.val + 2, by omega⟩) / h1)) := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    have hrelu := NeuralNetwork.lipschitzWith_relu.dist_le_mul
      ((a - x ⟨i.val + 2, by omega⟩) / h1) ((b - x ⟨i.val + 2, by omega⟩) / h1)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hrelu
    refine hrelu.trans_eq ?_
    rw [show (a - x ⟨i.val + 2, by omega⟩) / h1 - (b - x ⟨i.val + 2, by omega⟩) / h1 =
      (1 / h1) * (a - b) by ring, abs_mul, abs_of_pos (one_div_pos.mpr hh1)]
    rfl
  exact (hL0.sub hL1).add hL2

private lemma exists_nodalHatFun_w10 {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (i : Fin (N - 1)) :
    ∃ u : H10UnitInterval,
      (∀ t : Icc (0 : ℝ) 1, h10RepL u t = nodalHatFun hN x i t.1) ∧
      (h10ValueL u : ℝ → ℝ) =ᵐ[volume.restrict (unitOpenInterval : Set ℝ)] nodalHatFun hN x i ∧
      (h10GradL u : ℝ → ℝ) =ᵐ[volume.restrict (unitOpenInterval : Set ℝ)]
        deriv (nodalHatFun hN x i) := by
  obtain ⟨K, hK⟩ := lipschitzWith_nodalHatFun hN hx i
  have hac : AbsolutelyContinuousOnInterval (nodalHatFun hN x i) 0 1 :=
    (hK.lipschitzOnWith (s := uIcc 0 1)).absolutelyContinuousOnInterval
  have hmeas : AEStronglyMeasurable (deriv (nodalHatFun hN x i))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (measurable_deriv (nodalHatFun hN x i)).aestronglyMeasurable
  have hdf : MemLp (deriv (nodalHatFun hN x i)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine MemLp.of_bound hmeas (K : ℝ) ?_
    filter_upwards [ae_mem_iUnion_Ioo_of_subdivision hx] with t _
    exact norm_deriv_le_of_lipschitz hK
  obtain ⟨U, hval, hgrad⟩ := hac.exists_w1p_value_gradient_ae_eq hdf
  let fMap : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t ↦ nodalHatFun hN x i t.1, (continuous_nodalHatFun hN hx.strictMono i).comp
      continuous_subtype_val⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one U = fMap := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one U fMap).mpr
    filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]
    exact ht
  have hmem0 : U ∈ TauCeti.w1p0Submodule volume unitOpenInterval 2 := by
    apply (TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) zero_lt_one U).mpr
    rw [TauCeti.W1p.intervalTraceL_apply, hrep]
    exact Prod.ext (nodalHatFun_zero hN hx i) (nodalHatFun_one hN hx i)
  refine ⟨⟨U, hmem0⟩, fun t ↦ ?_, ?_, ?_⟩
  · rw [h10RepL_apply, hrep]
    rfl
  · rw [h10ValueL_apply]
    exact hval
  · rw [h10GradL_apply]
    exact hgrad

/-- Lift of the `i`-th interior nodal hat basis function `nodalHatFun hN x i` to
`H10UnitInterval` (`H_0^1(0, 1)`). -/
def nodalHatH10 {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (i : Fin (N - 1)) : H10UnitInterval :=
  (exists_nodalHatFun_w10 hN hx i).choose

/-- Continuous representative of `nodalHatH10 hN hx i` on `[0, 1]` evaluates everywhere to
`nodalHatFun hN x i`. -/
@[grind =]
theorem h10RepL_nodalHatH10_apply {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (i : Fin (N - 1)) (t : Icc (0 : ℝ) 1) :
    h10RepL (nodalHatH10 hN hx i) t = nodalHatFun hN x i t.1 :=
  (exists_nodalHatFun_w10 hN hx i).choose_spec.1 t

/-- Almost everywhere on `(0, 1)`, `h10ValueL (nodalHatH10 hN hx i)` agrees with
`nodalHatFun hN x i`. -/
theorem h10ValueL_nodalHatH10_ae {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (i : Fin (N - 1)) :
    (h10ValueL (nodalHatH10 hN hx i) : ℝ → ℝ) =ᵐ[volume.restrict (unitOpenInterval : Set ℝ)]
      nodalHatFun hN x i :=
  (exists_nodalHatFun_w10 hN hx i).choose_spec.2.1

/-- Almost everywhere on `(0, 1)`, `h10GradL (nodalHatH10 hN hx i)` agrees with
`deriv (nodalHatFun hN x i)`. -/
theorem h10GradL_nodalHatH10_ae {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (i : Fin (N - 1)) :
    (h10GradL (nodalHatH10 hN hx i) : ℝ → ℝ) =ᵐ[volume.restrict (unitOpenInterval : Set ℝ)]
      deriv (nodalHatFun hN x i) :=
  (exists_nodalHatFun_w10 hN hx i).choose_spec.2.2

/-- On each open mesh cell `(x k.castSucc, x k.succ)`, the weak derivative of `nodalHatH10 hN hx i`
agrees almost everywhere with the constant slope `nodalHatSlope x i k`. -/
theorem h10GradL_nodalHatH10_ae_cell {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (i : Fin (N - 1)) (k : Fin N) :
    (h10GradL (nodalHatH10 hN hx i) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (x k.castSucc) (x k.succ))]
      fun _ ↦ nodalHatSlope x i k := by
  have hsub : Ioo (x k.castSucc) (x k.succ) ⊆ (unitOpenInterval : Set ℝ) := by
    rw [coe_unitOpenInterval]
    exact Ioo_subset_Ioo (hx.isIntervalSubdivision.mem_Icc k.castSucc).1
      (hx.isIntervalSubdivision.mem_Icc k.succ).2
  have hae := ae_restrict_of_ae_restrict_of_subset hsub (h10GradL_nodalHatH10_ae hN hx i)
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht htk
  rw [ht, deriv_nodalHatFun_of_mem_Ioo hN hx.strictMono i htk]

/-- Linear combination `∑ i : Fin (N - 1), c i • nodalHatH10 hN hx i` in `H_0^1(0, 1)`. -/
def nodalHatExpansionH10 {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (c : Fin (N - 1) → ℝ) : H10UnitInterval :=
  ∑ i : Fin (N - 1), c i • nodalHatH10 hN hx i

/-- Definitional unfolding of `nodalHatExpansionH10`. -/
theorem nodalHatExpansionH10_def {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (c : Fin (N - 1) → ℝ) :
    nodalHatExpansionH10 hN hx c = ∑ i : Fin (N - 1), c i • nodalHatH10 hN hx i := by rfl

/-- The continuous representative of `nodalHatExpansionH10 hN hx c` on `[0, 1]` evaluates
everywhere to `nodalHatExpansion hN x c`. -/
@[grind =]
theorem h10RepL_nodalHatExpansionH10_apply {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (c : Fin (N - 1) → ℝ) (t : Icc (0 : ℝ) 1) :
    h10RepL (nodalHatExpansionH10 hN hx c) t = nodalHatExpansion hN x c t.1 := by
  rw [nodalHatExpansionH10_def, map_sum, ContinuousMap.coe_sum, Finset.sum_apply,
    nodalHatExpansion_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, h10RepL_nodalHatH10_apply]

/-- Almost everywhere on `(0, 1)`, `h10ValueL (nodalHatExpansionH10 hN hx c)` agrees with
`nodalHatExpansion hN x c`. -/
theorem h10ValueL_nodalHatExpansionH10_ae {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (c : Fin (N - 1) → ℝ) :
    (h10ValueL (nodalHatExpansionH10 hN hx c) : ℝ → ℝ)
        =ᵐ[volume.restrict (unitOpenInterval : Set ℝ)]
      nodalHatExpansion hN x c := by
  filter_upwards [h10ValueL_ae_eq_h10RepL (nodalHatExpansionH10 hN hx c),
    ae_restrict_mem measurableSet_Ioo] with t ht hmem
  rw [ht, h10RepL_nodalHatExpansionH10_apply, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]

/-- On each open mesh cell `(x k.castSucc, x k.succ)`, the weak derivative of
`nodalHatExpansionH10 hN hx c` agrees almost everywhere with the constant cell slope
`∑ i, c i * nodalHatSlope x i k`. -/
theorem h10GradL_nodalHatExpansionH10_ae_cell {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (c : Fin (N - 1) → ℝ) (k : Fin N) :
    (h10GradL (nodalHatExpansionH10 hN hx c) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo (x k.castSucc) (x k.succ))]
      fun _ ↦ ∑ i : Fin (N - 1), c i * nodalHatSlope x i k := by
  have hsub : Ioo (x k.castSucc) (x k.succ) ⊆ (unitOpenInterval : Set ℝ) := by
    rw [coe_unitOpenInterval]
    exact Ioo_subset_Ioo (hx.isIntervalSubdivision.mem_Icc k.castSucc).1
      (hx.isIntervalSubdivision.mem_Icc k.succ).2
  have hsum_ae :
      (h10GradL (nodalHatExpansionH10 hN hx c) : ℝ → ℝ)
          =ᵐ[volume.restrict (Ioo (x k.castSucc) (x k.succ))]
        fun t ↦ ∑ i : Fin (N - 1), c i * (h10GradL (nodalHatH10 hN hx i) : ℝ → ℝ) t := by
    rw [nodalHatExpansionH10_def, map_sum]
    have hs : ∀ s : Finset (Fin (N - 1)),
        ((∑ i ∈ s, h10GradL (c i • nodalHatH10 hN hx i) : UnitL2) : ℝ → ℝ)
          =ᵐ[volume.restrict (Ioo (x k.castSucc) (x k.succ))]
        fun t ↦ ∑ i ∈ s, c i * (h10GradL (nodalHatH10 hN hx i) : ℝ → ℝ) t := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
          (Lp.coeFn_zero ℝ 2 (volume.restrict (unitOpenInterval : Set ℝ)))] with t ht
        change ((0 : UnitL2) : ℝ → ℝ) t = 0
        exact ht
      | @insert a s has ih =>
        rw [Finset.sum_insert has]
        have hadd := ae_restrict_of_ae_restrict_of_subset hsub
          (Lp.coeFn_add (h10GradL (c a • nodalHatH10 hN hx a))
            (∑ i ∈ s, h10GradL (c i • nodalHatH10 hN hx i)))
        have hsmul := ae_restrict_of_ae_restrict_of_subset hsub
          (Lp.coeFn_smul (c a) (h10GradL (nodalHatH10 hN hx a)))
        filter_upwards [hadd, hsmul, ih] with t ht_add ht_smul ht_ih
        rw [Finset.sum_insert has, ht_add, Pi.add_apply, map_smul, ht_smul, Pi.smul_apply,
          smul_eq_mul, ht_ih]
    exact hs Finset.univ
  have hcell : ∀ i : Fin (N - 1), ∀ᵐ t ∂(volume.restrict (Ioo (x k.castSucc) (x k.succ))),
      (h10GradL (nodalHatH10 hN hx i) : ℝ → ℝ) t = nodalHatSlope x i k :=
    fun i ↦ h10GradL_nodalHatH10_ae_cell hN hx i k
  rw [← ae_all_iff] at hcell
  filter_upwards [hsum_ae, hcell] with t hst hct
  rw [hst]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hct i]

private lemma nodalHatFun_eqOn_affine_cell {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (i : Fin (N - 1)) (k : Fin N) :
    ∃ A : ℝ →ᴬ[ℝ] ℝ, Set.EqOn (nodalHatFun hN x i) A (Set.Icc (x k.castSucc) (x k.succ)) := by
  by_cases hk1 : k.val = i.val
  · have hcs : x k.castSucc = x ⟨i.val, by omega⟩ := congrArg x (Fin.ext hk1)
    have hsc : x k.succ = x ⟨i.val + 1, by omega⟩ := congrArg x (Fin.ext (by simp [hk1]))
    let h := meshStep x ⟨i.val, by omega⟩
    let A : ℝ →ᴬ[ℝ] ℝ :=
      (1 / h) • (ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ (x ⟨i.val, by omega⟩))
    refine ⟨A, fun t ht ↦ ?_⟩
    rw [hcs, hsc] at ht
    rw [nodalHatFun_eq_left_cell hN hx i ht]
    simp only [A, ContinuousAffineMap.coe_smul, ContinuousAffineMap.coe_sub,
      ContinuousAffineMap.coe_id, ContinuousAffineMap.coe_const, Pi.smul_apply, Pi.sub_apply,
      id_eq, Function.const_apply, smul_eq_mul]
    ring
  · by_cases hk2 : k.val = i.val + 1
    · have hcs : x k.castSucc = x ⟨i.val + 1, by omega⟩ := congrArg x (Fin.ext hk2)
      have hsc : x k.succ = x ⟨i.val + 2, by omega⟩ := congrArg x (Fin.ext (by simp [hk2]))
      let h := meshStep x ⟨i.val + 1, by omega⟩
      let A : ℝ →ᴬ[ℝ] ℝ := (1 / h) •
        (ContinuousAffineMap.const ℝ ℝ (x ⟨i.val + 2, by omega⟩) - ContinuousAffineMap.id ℝ ℝ)
      refine ⟨A, fun t ht ↦ ?_⟩
      rw [hcs, hsc] at ht
      rw [nodalHatFun_eq_right_cell hN hx i ht]
      simp only [A, ContinuousAffineMap.coe_smul, ContinuousAffineMap.coe_sub,
        ContinuousAffineMap.coe_id, ContinuousAffineMap.coe_const, Pi.smul_apply, Pi.sub_apply,
        id_eq, Function.const_apply, smul_eq_mul]
      ring
    · refine ⟨ContinuousAffineMap.const ℝ ℝ (0 : ℝ), fun t ht ↦ ?_⟩
      exact nodalHatFun_eq_zero_of_cell_ne hN hx hk1 hk2 ht

/-- Intrinsic conforming linear finite element space `V_h ⊂ H_0^1(0, 1)` associated with a strict
subdivision `x` of `[0, 1]`: elements whose continuous representative on `[0, 1]` is affine on
every closed cell `[x k.castSucc, x k.succ]`. -/
def feSubspace {N : ℕ} (_hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (_hx : Order.IsStrictIntervalSubdivision x 0 1) : Submodule ℝ H10UnitInterval where
  carrier := {v : H10UnitInterval | ∀ k : Fin N, ∃ A : ℝ →ᴬ[ℝ] ℝ,
    Set.EqOn (fun s ↦ h10RepL v (projIcc 0 1 zero_le_one s)) A (Set.Icc (x k.castSucc) (x k.succ))}
  zero_mem' k := ⟨0, fun _ _ ↦ by simp⟩
  add_mem' {u v} hu hv k := by
    obtain ⟨Au, hAu⟩ := hu k
    obtain ⟨Av, hAv⟩ := hv k
    refine ⟨Au + Av, fun s hs ↦ ?_⟩
    simp only [map_add, ContinuousMap.add_apply, ContinuousAffineMap.coe_add, Pi.add_apply, hAu hs,
      hAv hs]
  smul_mem' c {v} hv k := by
    obtain ⟨A, hA⟩ := hv k
    refine ⟨c • A, fun s hs ↦ ?_⟩
    simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul, ContinuousAffineMap.coe_smul,
      Pi.smul_apply, hA hs]

/-- Definitional characterization of membership in `feSubspace hN hx`. -/
theorem mem_feSubspace_def {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (v : H10UnitInterval) :
    (v ∈ feSubspace hN hx) = (∀ k : Fin N, ∃ A : ℝ →ᴬ[ℝ] ℝ,
      Set.EqOn (fun s ↦ h10RepL v (projIcc 0 1 zero_le_one s)) A
        (Set.Icc (x k.castSucc) (x k.succ))) := by rfl

/-- Characterization of membership in `feSubspace hN hx` by cellwise affineness on `[0, 1]`. -/
@[simp, grind =]
theorem mem_feSubspace_iff {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (v : H10UnitInterval) :
    v ∈ feSubspace hN hx ↔ ∀ k : Fin N, ∃ A : ℝ →ᴬ[ℝ] ℝ,
      Set.EqOn (fun s ↦ h10RepL v (projIcc 0 1 zero_le_one s)) A
        (Set.Icc (x k.castSucc) (x k.succ)) := by rfl

/-- Each interior nodal hat basis lift `nodalHatH10 hN hx i` belongs to `feSubspace hN hx`. -/
theorem nodalHatH10_mem_feSubspace {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (i : Fin (N - 1)) :
    nodalHatH10 hN hx i ∈ feSubspace hN hx := by
  rw [mem_feSubspace_iff]
  intro k
  obtain ⟨A, hA⟩ := nodalHatFun_eqOn_affine_cell hN hx.strictMono i k
  refine ⟨A, fun s hs ↦ ?_⟩
  have hsIcc : s ∈ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (hx.isIntervalSubdivision.mem_Icc k.castSucc).1
      (hx.isIntervalSubdivision.mem_Icc k.succ).2 hs
  dsimp only
  rw [projIcc_of_mem zero_le_one hsIcc, h10RepL_nodalHatH10_apply]
  exact hA hs

/-- Every linear combination `nodalHatExpansionH10 hN hx c` belongs to `feSubspace hN hx`. -/
theorem nodalHatExpansionH10_mem_feSubspace {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (c : Fin (N - 1) → ℝ) :
    nodalHatExpansionH10 hN hx c ∈ feSubspace hN hx := by
  rw [nodalHatExpansionH10_def]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (nodalHatH10_mem_feSubspace hN hx i)

private def interiorNodeIcc {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (i : Fin (N - 1)) : Icc (0 : ℝ) 1 :=
  ⟨x ⟨i.val + 1, by omega⟩, hx.isIntervalSubdivision.mem_Icc ⟨i.val + 1, by omega⟩⟩

/-- Every element `v ∈ feSubspace hN hx` equals the nodal hat expansion with coefficients
`i ↦ h10RepL v (x_{i+1})`. -/
theorem eq_nodalHatExpansionH10_of_mem_feSubspace {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {v : H10UnitInterval}
    (hv : v ∈ feSubspace hN hx) :
    v = nodalHatExpansionH10 hN hx
      (fun i ↦ h10RepL v ⟨x ⟨i.val + 1, by omega⟩,
        hx.isIntervalSubdivision.mem_Icc ⟨i.val + 1, by omega⟩⟩) := by
  apply h10RepL_injective
  ext t
  let g : ℝ → ℝ := fun s ↦ h10RepL v (projIcc 0 1 zero_le_one s)
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    rw [projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one)]
    exact h10RepL_zero v
  have hg1 : g 1 = 0 := by
    dsimp only [g]
    rw [projIcc_of_mem zero_le_one (right_mem_Icc.mpr zero_le_one)]
    exact h10RepL_one v
  have haff : ∀ k : Fin N, ∃ A : ℝ →ᴬ[ℝ] ℝ, Set.EqOn g A (Set.Icc (x k.castSucc) (x k.succ)) :=
    (mem_feSubspace_iff hN hx v).mp hv
  have heq := eqOn_nodalHatExpansion_of_cellwise_affine hN hx hg0 hg1 haff t.2
  have hcoeff : (fun i : Fin (N - 1) ↦ g (x ⟨i.val + 1, by omega⟩)) =
      fun i : Fin (N - 1) ↦ h10RepL v ⟨x ⟨i.val + 1, by omega⟩,
        hx.isIntervalSubdivision.mem_Icc ⟨i.val + 1, by omega⟩⟩ := by
    ext i
    dsimp only [g]
    rw [projIcc_of_mem zero_le_one (hx.isIntervalSubdivision.mem_Icc ⟨i.val + 1, by omega⟩)]
  rw [hcoeff] at heq
  simpa only [g, projIcc_of_mem zero_le_one t.2, h10RepL_nodalHatExpansionH10_apply] using heq

/-- Continuous-representative pointwise identity
`h10RepL v t = nodalHatExpansion hN x (fun i ↦ h10RepL v (x_{i+1})) t.1` for every
`v ∈ feSubspace hN hx`. -/
theorem h10RepL_eq_nodalHatExpansion_of_mem_feSubspace {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {v : H10UnitInterval}
    (hv : v ∈ feSubspace hN hx) (t : Icc (0 : ℝ) 1) :
    h10RepL v t =
      nodalHatExpansion hN x
        (fun i ↦ h10RepL v ⟨x ⟨i.val + 1, by omega⟩,
          hx.isIntervalSubdivision.mem_Icc ⟨i.val + 1, by omega⟩⟩) t.1 := by
  conv_lhs => rw [eq_nodalHatExpansionH10_of_mem_feSubspace hN hx hv]
  exact h10RepL_nodalHatExpansionH10_apply hN hx _ t

/-- The finite element space `feSubspace hN hx` equals the `ℝ`-linear span of the lifted interior
nodal hat basis functions `nodalHatH10 hN hx`. -/
theorem feSubspace_eq_span_nodalHatH10 {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) :
    feSubspace hN hx = Submodule.span ℝ (Set.range (nodalHatH10 hN hx)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro v hv
    rw [eq_nodalHatExpansionH10_of_mem_feSubspace hN hx hv, nodalHatExpansionH10_def]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    exact nodalHatH10_mem_feSubspace hN hx i

/-- The lifted interior nodal hat functions `nodalHatH10 hN hx` are `ℝ`-linearly independent in
`H10UnitInterval`. -/
theorem linearIndependent_nodalHatH10 {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) :
    LinearIndependent ℝ (nodalHatH10 hN hx) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hrep := congrArg (fun u : H10UnitInterval ↦ h10RepL u (interiorNodeIcc hN hx j)) hc
  rw [map_sum, ContinuousMap.coe_sum, Finset.sum_apply, map_zero, ContinuousMap.zero_apply] at hrep
  have hval :
      (∑ i : Fin (N - 1), (c i • h10RepL (nodalHatH10 hN hx i)) (interiorNodeIcc hN hx j)) =
        c j := by
    have heq :
        (∑ i : Fin (N - 1), (c i • h10RepL (nodalHatH10 hN hx i)) (interiorNodeIcc hN hx j)) =
          nodalHatExpansion hN x c (x ⟨j.val + 1, by omega⟩) := by
      rw [nodalHatExpansion_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, h10RepL_nodalHatH10_apply]
      rfl
    rw [heq, nodalHatExpansion_apply_interiorNode hN hx.strictMono c j]
  rw [← hval]
  refine Eq.trans ?_ hrep
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]

/-- Coordinate linear equivalence `feSubspace hN hx ≃ₗ[ℝ] (Fin (N - 1) → ℝ)` extracting the
interior nodal values of `v ∈ V_h`. -/
def feSubspaceEquivFun {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) :
    feSubspace hN hx ≃ₗ[ℝ] (Fin (N - 1) → ℝ) where
  toFun v i := h10RepL v.1 (interiorNodeIcc hN hx i)
  map_add' u v := by ext i; simp
  map_smul' r v := by ext i; simp
  invFun c := ⟨nodalHatExpansionH10 hN hx c, nodalHatExpansionH10_mem_feSubspace hN hx c⟩
  left_inv v := Subtype.ext (eq_nodalHatExpansionH10_of_mem_feSubspace hN hx v.2).symm
  right_inv c := by
    ext j
    dsimp only
    rw [h10RepL_nodalHatExpansionH10_apply]
    exact nodalHatExpansion_apply_interiorNode hN hx.strictMono c j

/-- Canonical nodal Lagrange basis `Module.Basis (Fin (N - 1)) ℝ (feSubspace hN hx)` for the
conforming finite element space `V_h`. -/
def feBasis {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) :
    Module.Basis (Fin (N - 1)) ℝ (feSubspace hN hx) :=
  Module.Basis.ofEquivFun (feSubspaceEquivFun hN hx)

/-- Coercion of `feBasis hN hx i` to `H10UnitInterval` equals `nodalHatH10 hN hx i`. -/
@[simp, grind =]
theorem coe_feBasis {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (i : Fin (N - 1)) :
    (feBasis hN hx i : H10UnitInterval) = nodalHatH10 hN hx i := by
  rw [feBasis, Module.Basis.coe_ofEquivFun]
  dsimp only [feSubspaceEquivFun, LinearEquiv.coe_symm_mk]
  rw [nodalHatExpansionH10_def]
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- Representation coefficients of `v : feSubspace hN hx` in `feBasis hN hx` are the interior nodal
values `h10RepL v.1 (x_{i+1})`. -/
@[simp, grind =]
theorem feBasis_repr_apply {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (v : feSubspace hN hx) (i : Fin (N - 1)) :
    (feBasis hN hx).repr v i = h10RepL v.1 ⟨x ⟨i.val + 1, by omega⟩,
      hx.isIntervalSubdivision.mem_Icc ⟨i.val + 1, by omega⟩⟩ := by
  rw [feBasis, Module.Basis.ofEquivFun_repr_apply]
  rfl

/-- Finite-dimensionality of `feSubspace hN hx` over `ℝ`. -/
instance instFiniteDimensionalFeSubspace {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) :
    FiniteDimensional ℝ (feSubspace hN hx) :=
  Module.Finite.equiv (feSubspaceEquivFun hN hx).symm

/-- Completeness of `feSubspace hN hx` in `H_0^1(0, 1)`. -/
instance instCompleteSpaceFeSubspace {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) :
    CompleteSpace (feSubspace hN hx) :=
  FiniteDimensional.completeSpace ℝ (feSubspace hN hx)

/-- Exact real dimension `dim(V_h) = N - 1` of the conforming linear finite element space. -/
theorem finrank_feSubspace {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) :
    Module.finrank ℝ (feSubspace hN hx) = N - 1 := by
  rw [(feSubspaceEquivFun hN hx).finrank_eq, Module.finrank_fin_fun]

end HatLift

/-! ### 2. Standard Galerkin Finite Element Approximation and Linear System -/

section GalerkinFEM

/-- Standard Galerkin finite element solution predicate on `V_h = feSubspace hN hx`:
`u_h ∈ V_h` satisfies `convectionDiffusionBilin ε u_h v_h = modelRhsFunctional v_h` for all
`v_h ∈ V_h`. -/
def IsGalerkinFESolution {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (ε : ℝ) (u_h : H10UnitInterval) : Prop :=
  u_h ∈ feSubspace hN hx ∧
    ∀ v_h ∈ feSubspace hN hx, convectionDiffusionBilin ε u_h v_h = modelRhsFunctional v_h

/-- Definitional unfolding of `IsGalerkinFESolution`. -/
theorem isGalerkinFESolution_def {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (ε : ℝ) (u_h : H10UnitInterval) :
    IsGalerkinFESolution hN hx ε u_h = (u_h ∈ feSubspace hN hx ∧
      ∀ v_h ∈ feSubspace hN hx, convectionDiffusionBilin ε u_h v_h = modelRhsFunctional v_h) := by
  rfl

/-- Characterization of `IsGalerkinFESolution`. -/
@[simp, grind =]
theorem isGalerkinFESolution_iff {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (ε : ℝ) (u_h : H10UnitInterval) :
    IsGalerkinFESolution hN hx ε u_h ↔ u_h ∈ feSubspace hN hx ∧
      ∀ v_h ∈ feSubspace hN hx, convectionDiffusionBilin ε u_h v_h = modelRhsFunctional v_h := by
  rfl

/-- Unique Galerkin finite element solution `u_h ∈ V_h` for `ε > 0`, obtained from
`IsCoercive.galerkinSolution`. -/
def galerkinFESolution {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) : H10UnitInterval :=
  ((isCoercive_convectionDiffusionBilin hε).galerkinSolution (feSubspace hN hx)
    modelRhsFunctional : H10UnitInterval)

/-- Definitional unfolding of `galerkinFESolution`. -/
theorem galerkinFESolution_def {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    galerkinFESolution hN hx hε = ((isCoercive_convectionDiffusionBilin hε).galerkinSolution
      (feSubspace hN hx) modelRhsFunctional : H10UnitInterval) := by rfl

/-- `galerkinFESolution hN hx hε` lies in `feSubspace hN hx`. -/
theorem galerkinFESolution_mem_feSubspace {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    galerkinFESolution hN hx hε ∈ feSubspace hN hx :=
  ((isCoercive_convectionDiffusionBilin hε).galerkinSolution (feSubspace hN hx)
    modelRhsFunctional).2

/-- Variational equation `convectionDiffusionBilin ε (galerkinFESolution hN hx hε) v_h =
modelRhsFunctional v_h` for all `v_h ∈ feSubspace hN hx`. -/
theorem convectionDiffusionBilin_galerkinFESolution {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) {v_h : H10UnitInterval}
    (hv : v_h ∈ feSubspace hN hx) :
    convectionDiffusionBilin ε (galerkinFESolution hN hx hε) v_h = modelRhsFunctional v_h :=
  (isCoercive_convectionDiffusionBilin hε).apply_galerkinSolution_eq (feSubspace hN hx)
    modelRhsFunctional hv

/-- `galerkinFESolution hN hx hε` satisfies `IsGalerkinFESolution hN hx ε`. -/
theorem isGalerkinFESolution_galerkinFESolution {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    IsGalerkinFESolution hN hx ε (galerkinFESolution hN hx hε) :=
  ⟨galerkinFESolution_mem_feSubspace hN hx hε,
    fun _ hv ↦ convectionDiffusionBilin_galerkinFESolution hN hx hε hv⟩

/-- Uniqueness of the standard Galerkin finite element solution for `ε > 0`. -/
theorem eq_galerkinFESolution_of_isGalerkinFESolution {N : ℕ} (hN : 0 < N)
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε)
    {u_h : H10UnitInterval} (hu : IsGalerkinFESolution hN hx ε u_h) :
    u_h = galerkinFESolution hN hx hε :=
  congrArg Subtype.val ((isCoercive_convectionDiffusionBilin hε).eq_galerkinSolution
    (feSubspace hN hx) (u_W := ⟨u_h, hu.1⟩) hu.2)

/-- Existence and uniqueness of the Galerkin finite element solution `u_h ∈ V_h` for `ε > 0`. -/
theorem existsUnique_isGalerkinFESolution {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∃! u_h : H10UnitInterval, IsGalerkinFESolution hN hx ε u_h :=
  ⟨galerkinFESolution hN hx hε, isGalerkinFESolution_galerkinFESolution hN hx hε,
    fun _ hu ↦ eq_galerkinFESolution_of_isGalerkinFESolution hN hx hε hu⟩

/-- **Galerkin orthogonality**: `a_ε(u - u_h, v_h) = 0` for every `v_h ∈ V_h`. -/
theorem convectionDiffusionBilin_weakModelSolution_sub_galerkinFESolution {N : ℕ} (hN : 0 < N)
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε)
    {v_h : H10UnitInterval} (hv : v_h ∈ feSubspace hN hx) :
    convectionDiffusionBilin ε (weakModelSolution hε - galerkinFESolution hN hx hε) v_h = 0 := by
  rw [map_sub, sub_apply,
    convectionDiffusionBilin_weakModelSolution hε v_h,
    convectionDiffusionBilin_galerkinFESolution hN hx hε hv, sub_self]

/-- **Céa quasi-optimality** for the Galerkin finite element approximation `u_h` in `H_0^1(0, 1)`:
`‖u - u_h‖ ≤ ((ε + 1) / (ε / 2)) * ‖u - w_h‖` for all `w_h ∈ V_h`. -/
theorem norm_weakModelSolution_sub_galerkinFESolution_le {N : ℕ} (hN : 0 < N)
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε)
    {w_h : H10UnitInterval} (hw : w_h ∈ feSubspace hN hx) :
    ‖weakModelSolution hε - galerkinFESolution hN hx hε‖ ≤
      ((ε + 1) / (ε / 2)) * ‖weakModelSolution hε - w_h‖ := by
  have hcea := (isCoercive_convectionDiffusionBilin hε).norm_sub_galerkinProjector_le_of_bound
    (feSubspace hN hx) (half_pos hε)
    (fun v ↦ half_mul_norm_sq_le_convectionDiffusionBilin_self hε v)
    (by positivity : 0 ≤ ε + 1)
    (fun u v ↦ by
      simpa only [abs_of_pos hε] using abs_convectionDiffusionBilin_le ε u v)
    (weakModelSolution hε) hw
  have hproj :
      (isCoercive_convectionDiffusionBilin hε).galerkinProjector (feSubspace hN hx)
          (weakModelSolution hε) =
        galerkinFESolution hN hx hε := by
    rw [galerkinFESolution_def]
    refine ((isCoercive_convectionDiffusionBilin hε).eq_galerkinProjector (feSubspace hN hx)
      (galerkinFESolution_mem_feSubspace hN hx hε) fun w hw' ↦ ?_).symm
    rw [galerkinFESolution_def,
      (isCoercive_convectionDiffusionBilin hε).apply_galerkinSolution_eq _ _ hw',
      convectionDiffusionBilin_weakModelSolution hε w]
  rwa [hproj] at hcea

/-- Interior nodal coefficient vector `[u_h(x_1), ..., u_h(x_{N-1})]^T` of `galerkinFESolution`. -/
def galerkinCoeffVec {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) : Fin (N - 1) → ℝ :=
  fun i ↦ h10RepL (galerkinFESolution hN hx hε) (interiorNodeIcc hN hx i)

/-- Definitional unfolding of `galerkinCoeffVec`. -/
theorem galerkinCoeffVec_def {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    galerkinCoeffVec hN hx hε =
      fun i ↦ h10RepL (galerkinFESolution hN hx hε) ⟨x ⟨i.val + 1, by omega⟩,
        hx.isIntervalSubdivision.mem_Icc ⟨i.val + 1, by omega⟩⟩ := by rfl

@[simp, grind =]
theorem galerkinCoeffVec_apply {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) (i : Fin (N - 1)) :
    galerkinCoeffVec hN hx hε i = h10RepL (galerkinFESolution hN hx hε)
      ⟨x ⟨i.val + 1, by omega⟩, hx.isIntervalSubdivision.mem_Icc ⟨i.val + 1, by omega⟩⟩ := by rfl

/-- Pointwise hat-basis expansion function `u_h(t) = ∑ i, u_h(x_{i+1}) φ_i(t)` on `ℝ`. -/
def galerkinFEFun {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) : ℝ → ℝ :=
  nodalHatExpansion hN x (galerkinCoeffVec hN hx hε)

/-- Definitional unfolding of `galerkinFEFun`. -/
theorem galerkinFEFun_def {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    galerkinFEFun hN hx hε = nodalHatExpansion hN x (galerkinCoeffVec hN hx hε) := by rfl

@[simp, grind =]
theorem galerkinFEFun_apply {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    galerkinFEFun hN hx hε t = nodalHatExpansion hN x (galerkinCoeffVec hN hx hε) t := by rfl

/-- Identification `galerkinFESolution hN hx hε = nodalHatExpansionH10 hN hx (galerkinCoeffVec ...)`
in `H_0^1(0, 1)`. -/
theorem galerkinFESolution_eq_nodalHatExpansionH10 {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    galerkinFESolution hN hx hε = nodalHatExpansionH10 hN hx (galerkinCoeffVec hN hx hε) :=
  eq_nodalHatExpansionH10_of_mem_feSubspace hN hx (galerkinFESolution_mem_feSubspace hN hx hε)

/-- For every `t ∈ [0, 1]`, `h10RepL (galerkinFESolution hN hx hε) t = galerkinFEFun hN hx hε t.1`.
-/
theorem h10RepL_galerkinFESolution_apply {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) (t : Icc (0 : ℝ) 1) :
    h10RepL (galerkinFESolution hN hx hε) t = galerkinFEFun hN hx hε t.1 := by
  rw [galerkinFESolution_eq_nodalHatExpansionH10 hN hx hε, h10RepL_nodalHatExpansionH10_apply,
    galerkinFEFun_apply]

/-- Tridiagonal FEM stiffness matrix `K ∈ ℝ^{(N-1)×(N-1)}` with entries
`K_{i,i} = 1/h_{i-1} + 1/h_i` and `K_{i,i-1} = -1/h_{i-1}`, `K_{i,i+1} = -1/h_i`. -/
def stiffnessMatrix {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 / meshStep x ⟨i.val, by omega⟩ + 1 / meshStep x ⟨i.val + 1, by omega⟩
    else if j.val + 1 = i.val then -(1 / meshStep x ⟨i.val, by omega⟩)
    else if i.val + 1 = j.val then -(1 / meshStep x ⟨i.val + 1, by omega⟩)
    else 0

/-- Definitional unfolding of `stiffnessMatrix`. -/
theorem stiffnessMatrix_def {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) :
    stiffnessMatrix hN x = Matrix.of fun i j ↦
      if i = j then 1 / meshStep x ⟨i.val, by omega⟩ + 1 / meshStep x ⟨i.val + 1, by omega⟩
      else if j.val + 1 = i.val then -(1 / meshStep x ⟨i.val, by omega⟩)
      else if i.val + 1 = j.val then -(1 / meshStep x ⟨i.val + 1, by omega⟩)
      else 0 := by rfl

@[simp, grind =]
theorem stiffnessMatrix_apply {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (i j : Fin (N - 1)) :
    stiffnessMatrix hN x i j =
      if i = j then 1 / meshStep x ⟨i.val, by omega⟩ + 1 / meshStep x ⟨i.val + 1, by omega⟩
      else if j.val + 1 = i.val then -(1 / meshStep x ⟨i.val, by omega⟩)
      else if i.val + 1 = j.val then -(1 / meshStep x ⟨i.val + 1, by omega⟩)
      else 0 := by rfl

/-- Skew-symmetric tridiagonal FEM convection matrix `C ∈ ℝ^{(N-1)×(N-1)}` with entries
`C_{i,i-1} = -1/2`, `C_{i,i} = 0`, `C_{i,i+1} = 1/2`. -/
def convectionMatrix (N : ℕ) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  Matrix.of fun i j ↦
    if j.val + 1 = i.val then -(1 / 2 : ℝ)
    else if i.val + 1 = j.val then (1 / 2 : ℝ)
    else 0

/-- Definitional unfolding of `convectionMatrix`. -/
theorem convectionMatrix_def (N : ℕ) :
    convectionMatrix N = Matrix.of fun i j ↦
      if j.val + 1 = i.val then -(1 / 2 : ℝ)
      else if i.val + 1 = j.val then (1 / 2 : ℝ)
      else 0 := by rfl

@[simp, grind =]
theorem convectionMatrix_apply (N : ℕ) (i j : Fin (N - 1)) :
    convectionMatrix N i j =
      if j.val + 1 = i.val then -(1 / 2 : ℝ)
      else if i.val + 1 = j.val then (1 / 2 : ℝ)
      else 0 := by rfl

/-- Standard Galerkin FEM system matrix `A = ε K + C`. -/
def systemMatrix {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  ε • stiffnessMatrix hN x + convectionMatrix N

/-- Definitional unfolding of `systemMatrix`. -/
theorem systemMatrix_def {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ) :
    systemMatrix hN x ε = ε • stiffnessMatrix hN x + convectionMatrix N := by rfl

@[simp, grind =]
theorem systemMatrix_apply {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ)
    (i j : Fin (N - 1)) :
    systemMatrix hN x ε i j = ε * stiffnessMatrix hN x i j + convectionMatrix N i j := by rfl

/-- Standard Galerkin FEM load vector `f ∈ ℝ^{N-1}` with entries `f_i = (h_{i-1} + h_i) / 2`. -/
def loadVector {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) : Fin (N - 1) → ℝ :=
  fun i ↦ (meshStep x ⟨i.val, by omega⟩ + meshStep x ⟨i.val + 1, by omega⟩) / 2

/-- Definitional unfolding of `loadVector`. -/
theorem loadVector_def {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) :
    loadVector hN x =
      fun i ↦ (meshStep x ⟨i.val, by omega⟩ + meshStep x ⟨i.val + 1, by omega⟩) / 2 := by rfl

@[simp, grind =]
theorem loadVector_apply {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (i : Fin (N - 1)) :
    loadVector hN x i = (meshStep x ⟨i.val, by omega⟩ + meshStep x ⟨i.val + 1, by omega⟩) / 2 := by
  rfl

private lemma intervalIntegral_unitOpenInterval_eq_sum_cells {N : ℕ} (_hN : 0 < N)
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo (0 : ℝ) 1) volume) :
    ∫ t in (0 : ℝ)..1, f t = ∑ k : Fin N, ∫ t in x k.castSucc..x k.succ, f t := by
  have hint_all : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hf
  have hsub : ∀ k, ∀ hk : k < N, IntervalIntegrable f volume
      (x ⟨k, Nat.lt_succ_of_lt hk⟩) (x ⟨k + 1, Nat.add_lt_add_right hk 1⟩) :=
    fun k hk ↦ by
      refine hint_all.mono_set (uIcc_subset_uIcc ?_ ?_)
      · rw [Set.uIcc_of_le zero_le_one]
        exact hx.isIntervalSubdivision.mem_Icc ⟨k, Nat.lt_succ_of_lt hk⟩
      · rw [Set.uIcc_of_le zero_le_one]
        exact hx.isIntervalSubdivision.mem_Icc ⟨k + 1, Nat.add_lt_add_right hk 1⟩
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ ↦ if h : k < N + 1 then x ⟨k, h⟩ else 1) (n := N) fun k hk ↦ by
      simp only [Nat.lt_succ_of_lt hk, Nat.add_lt_add_right hk 1, ↓reduceDIte]
      exact hsub k hk
  simp only [Nat.zero_lt_succ, ↓reduceDIte, lt_add_one] at hsum
  have hx0 : x ⟨0, Nat.zero_lt_succ N⟩ = 0 := hx.isIntervalSubdivision.apply_zero
  have hxN : x ⟨N, lt_add_one N⟩ = 1 := by
    simpa [Fin.last] using hx.isIntervalSubdivision.apply_last
  rw [hx0, hxN, ← Fin.sum_univ_eq_sum_range] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Nat.lt_succ_of_lt k.isLt, Nat.add_lt_add_right k.isLt 1, ↓reduceDIte]
  rfl

/-- Congruence of cell interval integrals under a.e. equality on the open cell `(x_k, x_{k+1})`. -/
theorem intervalIntegral_cell_congr_ae {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (k : Fin N) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo (x k.castSucc) (x k.succ))] g) :
    ∫ t in x k.castSucc..x k.succ, f t = ∫ t in x k.castSucc..x k.succ, g t := by
  have hle : x k.castSucc ≤ x k.succ := (hx.apply_castSucc_lt_succ k).le
  rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae h

/-- Cell integral of the weak gradient of `nodalHatH10 hN hx i` over `(x_k, x_{k+1})`. -/
theorem integral_h10GradL_cell_nodalHatH10 {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (i : Fin (N - 1)) (k : Fin N) :
    ∫ t in x k.castSucc..x k.succ, h10GradL (nodalHatH10 hN hx i) t =
      nodalHatSlope x i k * meshStep x k := by
  rw [intervalIntegral_cell_congr_ae hx k (h10GradL_nodalHatH10_ae_cell hN hx i k),
    intervalIntegral.integral_const, smul_eq_mul, mul_comm, meshStep_apply]

/-- Cell integral of the product of weak gradients of `nodalHatH10 hN hx j` and
`nodalHatH10 hN hx i`. -/
theorem integral_h10GradL_mul_cell_nodalHatH10 {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (i j : Fin (N - 1)) (k : Fin N) :
    ∫ t in x k.castSucc..x k.succ,
        h10GradL (nodalHatH10 hN hx j) t * h10GradL (nodalHatH10 hN hx i) t =
      nodalHatSlope x i k * nodalHatSlope x j k * meshStep x k := by
  have hmul :
      (fun t ↦ h10GradL (nodalHatH10 hN hx j) t * h10GradL (nodalHatH10 hN hx i) t)
          =ᵐ[volume.restrict (Ioo (x k.castSucc) (x k.succ))]
        fun _ ↦ nodalHatSlope x i k * nodalHatSlope x j k := by
    filter_upwards [h10GradL_nodalHatH10_ae_cell hN hx j k,
      h10GradL_nodalHatH10_ae_cell hN hx i k] with t hj hi
    rw [hj, hi, mul_comm]
  rw [intervalIntegral_cell_congr_ae hx k hmul, intervalIntegral.integral_const, smul_eq_mul,
    mul_comm, meshStep_apply]

private lemma sum_two_cells_fin {N : ℕ} (kL kR : Fin N) (hkLR : kL ≠ kR)
    (g : Fin N → ℝ) (hzero : ∀ k : Fin N, k ≠ kL → k ≠ kR → g k = 0) :
    ∑ k : Fin N, g k = g kL + g kR := by
  rw [← Finset.sum_subset (Finset.subset_univ ({kL, kR} : Finset (Fin N)))]
  · rw [Finset.sum_pair hkLR]
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact hzero k hk.1 hk.2

private lemma sum_nodalHatSlope_mul_nodalHatSlope_mul_meshStep {N : ℕ} (hN : 0 < N)
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1) (i j : Fin (N - 1)) :
    ∑ k : Fin N, nodalHatSlope x i k * nodalHatSlope x j k * meshStep x k =
      stiffnessMatrix hN x i j := by
  let kL : Fin N := ⟨i.val, by omega⟩
  let kR : Fin N := ⟨i.val + 1, by omega⟩
  have hkLR : kL ≠ kR := fun h ↦ by have := congrArg Fin.val h; dsimp [kL, kR] at this; omega
  have hzero : ∀ k : Fin N, k ≠ kL → k ≠ kR →
      nodalHatSlope x i k * nodalHatSlope x j k * meshStep x k = 0 := by
    intro k h1 h2
    have h1' : k.val ≠ i.val := fun h ↦ h1 (Fin.ext h)
    have h2' : k.val ≠ i.val + 1 := fun h ↦ h2 (Fin.ext h)
    simp [nodalHatSlope_apply, h1', h2']
  rw [sum_two_cells_fin kL kR hkLR _ hzero]
  have hhL : meshStep x kL ≠ 0 := meshStep_ne_zero hx kL
  have hhR : meshStep x kR ≠ 0 := meshStep_ne_zero hx kR
  have hL1 : (1 / meshStep x kL) * meshStep x kL = 1 := one_div_mul_cancel hhL
  have hR1 : (1 / meshStep x kR) * meshStep x kR = 1 := one_div_mul_cancel hhR
  simp only [kL, kR] at hL1 hR1
  rw [stiffnessMatrix_apply]
  rcases eq_or_ne i j with rfl | hij
  · rw [ite_eq_left rfl]
    simp only [nodalHatSlope_apply, kL, kR, ite_true]
    have hne : i.val + 1 ≠ i.val := by omega
    simp only [hne, ite_false]
    calc (1 / meshStep x ⟨i.val, by omega⟩) * (1 / meshStep x ⟨i.val, by omega⟩) *
            meshStep x ⟨i.val, by omega⟩ +
          -(1 / meshStep x ⟨i.val + 1, by omega⟩) * -(1 / meshStep x ⟨i.val + 1, by omega⟩) *
            meshStep x ⟨i.val + 1, by omega⟩
        = (1 / meshStep x ⟨i.val, by omega⟩) *
            ((1 / meshStep x ⟨i.val, by omega⟩) * meshStep x ⟨i.val, by omega⟩) +
          (1 / meshStep x ⟨i.val + 1, by omega⟩) *
            ((1 / meshStep x ⟨i.val + 1, by omega⟩) * meshStep x ⟨i.val + 1, by omega⟩) := by ring
      _ = (1 / meshStep x ⟨i.val, by omega⟩) * 1 +
            (1 / meshStep x ⟨i.val + 1, by omega⟩) * 1 := by rw [hL1, hR1]
      _ = 1 / meshStep x ⟨i.val, by omega⟩ + 1 / meshStep x ⟨i.val + 1, by omega⟩ := by ring
  · rw [ite_eq_right hij]
    by_cases hji1 : j.val + 1 = i.val
    · rw [ite_eq_left hji1]
      simp only [nodalHatSlope_apply, kL, kR]
      split_ifs <;> first | contradiction | omega |
        (have hL1' :
            (1 / meshStep x ⟨j.val + 1, by omega⟩) * meshStep x ⟨j.val + 1, by omega⟩ = 1 := by
          simpa [hji1] using hL1
         have hstep : meshStep x ⟨i.val, by omega⟩ = meshStep x ⟨j.val + 1, by omega⟩ := by
           congr 1; ext; omega
         rw [hstep, mul_zero, zero_mul, add_zero]
         calc (1 / meshStep x ⟨j.val + 1, by omega⟩) * -(1 / meshStep x ⟨j.val + 1, by omega⟩) *
                 meshStep x ⟨j.val + 1, by omega⟩
             = -(1 / meshStep x ⟨j.val + 1, by omega⟩) *
                 ((1 / meshStep x ⟨j.val + 1, by omega⟩) * meshStep x ⟨j.val + 1, by omega⟩) := by
               ring
           _ = -(1 / meshStep x ⟨j.val + 1, by omega⟩) * 1 := by rw [hL1']
           _ = -(1 / meshStep x ⟨j.val + 1, by omega⟩) := by ring)
    · rw [ite_eq_right hji1]
      by_cases hij1 : i.val + 1 = j.val
      · rw [ite_eq_left hij1]
        simp only [nodalHatSlope_apply, kL, kR]
        split_ifs <;> first | contradiction | omega |
          (have hR1' : (1 / meshStep x ⟨j.val, by omega⟩) * meshStep x ⟨j.val, by omega⟩ = 1 := by
            simpa [hij1] using hR1
           have hstep : meshStep x ⟨i.val + 1, by omega⟩ = meshStep x ⟨j.val, by omega⟩ := by
             congr 1; ext; omega
           rw [hstep, mul_zero, zero_mul, zero_add]
           calc -(1 / meshStep x ⟨j.val, by omega⟩) * (1 / meshStep x ⟨j.val, by omega⟩) *
                 meshStep x ⟨j.val, by omega⟩
               = -(1 / meshStep x ⟨j.val, by omega⟩) *
                   ((1 / meshStep x ⟨j.val, by omega⟩) * meshStep x ⟨j.val, by omega⟩) := by ring
             _ = -(1 / meshStep x ⟨j.val, by omega⟩) * 1 := by rw [hR1']
             _ = -(1 / meshStep x ⟨j.val, by omega⟩) := by ring)
      · rw [ite_eq_right hij1]
        simp only [nodalHatSlope_apply, kL, kR]
        split_ifs <;> first | contradiction | omega | ring

/-- Exact assembly identity for the stiffness matrix `K`:
`⟪h10GradL (nodalHatH10 hN hx j), h10GradL (nodalHatH10 hN hx i)⟫_ℝ = stiffnessMatrix hN x i j`. -/
theorem inner_h10GradL_nodalHatH10 {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (i j : Fin (N - 1)) :
    ⟪h10GradL (nodalHatH10 hN hx j), h10GradL (nodalHatH10 hN hx i)⟫_ℝ =
      stiffnessMatrix hN x i j := by
  rw [inner_unitL2_eq_intervalIntegral]
  have hint : IntegrableOn
      (fun t ↦ h10GradL (nodalHatH10 hN hx j) t * h10GradL (nodalHatH10 hN hx i) t)
      (Ioo (0 : ℝ) 1) volume :=
    (Lp.memLp (h10GradL (nodalHatH10 hN hx i))).integrable_mul
      (Lp.memLp (h10GradL (nodalHatH10 hN hx j))) |>.congr
      (Eventually.of_forall fun t ↦ mul_comm _ _)
  rw [intervalIntegral_unitOpenInterval_eq_sum_cells hN hx hint]
  simp_rw [integral_h10GradL_mul_cell_nodalHatH10 hN hx i j]
  exact sum_nodalHatSlope_mul_nodalHatSlope_mul_meshStep hN hx i j

private lemma integral_nodalHatFun_cell {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (i : Fin (N - 1)) (k : Fin N) :
    ∫ t in x k.castSucc..x k.succ, nodalHatFun hN x i t =
      if k.val = i.val ∨ k.val = i.val + 1 then meshStep x k / 2 else 0 := by
  by_cases hk1 : k.val = i.val
  · rw [ite_eq_left (Or.inl hk1)]
    have hcs : x k.castSucc = x ⟨i.val, by omega⟩ := congrArg x (Fin.ext hk1)
    have hsc : x k.succ = x ⟨i.val + 1, by omega⟩ := congrArg x (Fin.ext (by simp [hk1]))
    let a := x k.castSucc; let b := x k.succ; let h := meshStep x k
    have hh : h = b - a := rfl
    have hh_ne : h ≠ 0 := meshStep_ne_zero hx k
    have hle : a ≤ b := (hx.apply_castSucc_lt_succ k).le
    have hcongr : ∫ t in a..b, nodalHatFun hN x i t = ∫ t in a..b, (t - a) / h := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hle] at ht
      have ht' : t ∈ Icc (x ⟨i.val, by omega⟩) (x ⟨i.val + 1, by omega⟩) := by
        simpa [a, b, hcs, hsc] using ht
      rw [nodalHatFun_eq_left_cell hN hx.strictMono i ht']
      have hk_eq : (⟨i.val, by omega⟩ : Fin N) = k := Fin.ext hk1.symm
      simp only [h, meshStep_apply, hk_eq]
      change (t - x ⟨i.val, by omega⟩) / (x k.succ - x k.castSucc) =
        (t - a) / (x k.succ - x k.castSucc)
      rw [← hcs]
    rw [hcongr]
    have hderiv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun y : ℝ ↦ (y - a) ^ 2 / (2 * h)) ((t - a) / h) t := by
      intro t _
      have hd : HasDerivAt (fun y : ℝ ↦ (y - a) * (y - a)) (1 * (t - a) + (t - a) * 1) t :=
        ((hasDerivAt_id t).sub_const a).mul ((hasDerivAt_id t).sub_const a)
      have hd' : HasDerivAt (fun y : ℝ ↦ (y - a) ^ 2) (2 * (t - a)) t := by
        simpa [sq, two_mul] using hd
      refine (hd'.div_const (2 * h)).congr_deriv ?_
      field_simp [hh_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_id.sub continuous_const).div_const h).intervalIntegrable a b)]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_zero]
    change (b - a) ^ 2 / (2 * h) = h / 2
    rw [← hh]
    field_simp [hh_ne]
  · by_cases hk2 : k.val = i.val + 1
    · rw [ite_eq_left (Or.inr hk2)]
      have hcs : x k.castSucc = x ⟨i.val + 1, by omega⟩ := congrArg x (Fin.ext hk2)
      have hsc : x k.succ = x ⟨i.val + 2, by omega⟩ := congrArg x (Fin.ext (by simp [hk2]))
      let a := x k.castSucc; let b := x k.succ; let h := meshStep x k
      have hh : h = b - a := rfl
      have hh_ne : h ≠ 0 := meshStep_ne_zero hx k
      have hle : a ≤ b := (hx.apply_castSucc_lt_succ k).le
      have hcongr : ∫ t in a..b, nodalHatFun hN x i t = ∫ t in a..b, (b - t) / h := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hle] at ht
        have ht' : t ∈ Icc (x ⟨i.val + 1, by omega⟩) (x ⟨i.val + 2, by omega⟩) := by
          simpa [a, b, hcs, hsc] using ht
        rw [nodalHatFun_eq_right_cell hN hx.strictMono i ht']
        have hk_eq : (⟨i.val + 1, by omega⟩ : Fin N) = k := Fin.ext hk2.symm
        simp only [h, meshStep_apply, hk_eq]
        change (x ⟨i.val + 2, by omega⟩ - t) / (x k.succ - x k.castSucc) =
          (b - t) / (x k.succ - x k.castSucc)
        rw [← hsc]
      rw [hcongr]
      have hderiv : ∀ t ∈ Set.uIcc a b,
          HasDerivAt (fun y : ℝ ↦ -((b - y) ^ 2) / (2 * h)) ((b - t) / h) t := by
        intro t _
        have hd0 : HasDerivAt (fun y : ℝ ↦ b - y) (-1) t := (hasDerivAt_id t).const_sub b
        have hd : HasDerivAt (fun y : ℝ ↦ (b - y) * (b - y)) ((-1) * (b - t) + (b - t) * (-1)) t :=
          hd0.mul hd0
        have hd' : HasDerivAt (fun y : ℝ ↦ -((b - y) ^ 2)) (2 * (b - t)) t := by
          have hneg : HasDerivAt (fun y : ℝ ↦ -((b - y) * (b - y)))
              (-((-1) * (b - t) + (b - t) * (-1))) t := hd.neg
          convert hneg using 1
          · ext y; ring
          · ring
        refine (hd'.div_const (2 * h)).congr_deriv ?_
        field_simp [hh_ne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (((continuous_const.sub continuous_id).div_const h).intervalIntegrable a b)]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
        zero_div, zero_sub]
      change -(-((b - a) ^ 2) / (2 * h)) = h / 2
      rw [← hh]
      field_simp [hh_ne]
    · rw [ite_eq_right (not_or.mpr ⟨hk1, hk2⟩)]
      have hle : x k.castSucc ≤ x k.succ := (hx.apply_castSucc_lt_succ k).le
      have hcongr : ∫ t in x k.castSucc..x k.succ, nodalHatFun hN x i t =
          ∫ _ in x k.castSucc..x k.succ, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hle] at ht
        exact nodalHatFun_eq_zero_of_cell_ne hN hx.strictMono hk1 hk2 ht
      rw [hcongr, intervalIntegral.integral_zero]

/-- Exact assembly identity for the load vector `f`:
`modelRhsFunctional (nodalHatH10 hN hx i) = loadVector hN x i`. -/
theorem modelRhsFunctional_nodalHatH10 {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (i : Fin (N - 1)) :
    modelRhsFunctional (nodalHatH10 hN hx i) = loadVector hN x i := by
  rw [modelRhsFunctional_eq_integral_h10ValueL]
  have hcongr0 : ∫ t in (0 : ℝ)..1, (h10ValueL (nodalHatH10 hN hx i) : ℝ → ℝ) t =
      ∫ t in (0 : ℝ)..1, nodalHatFun hN x i t := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (h10ValueL_nodalHatH10_ae hN hx i)
  have hint_hat : IntegrableOn (nodalHatFun hN x i) (Ioo (0 : ℝ) 1) volume :=
    ((continuous_nodalHatFun hN hx.strictMono i).continuousOn.integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  rw [hcongr0, intervalIntegral_unitOpenInterval_eq_sum_cells hN hx hint_hat]
  simp_rw [integral_nodalHatFun_cell hN hx i]
  let kL : Fin N := ⟨i.val, by omega⟩
  let kR : Fin N := ⟨i.val + 1, by omega⟩
  have hkLR : kL ≠ kR := fun h ↦ by have := congrArg Fin.val h; dsimp [kL, kR] at this; omega
  rw [sum_two_cells_fin kL kR hkLR _ fun k h1 h2 ↦ by
    have h1' : k.val ≠ i.val := fun h ↦ h1 (Fin.ext h)
    have h2' : k.val ≠ i.val + 1 := fun h ↦ h2 (Fin.ext h)
    simp [h1', h2']]
  simp only [kL, kR, true_or, or_true, ↓reduceIte, loadVector_apply]
  ring

private lemma inner_h10GradL_h10ValueL_nodalHatH10_aux {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (i j : Fin (N - 1)) :
    ⟪h10GradL (nodalHatH10 hN hx j), h10ValueL (nodalHatH10 hN hx i)⟫_ℝ =
      ∑ k : Fin N, nodalHatSlope x j k *
        (if k.val = i.val ∨ k.val = i.val + 1 then meshStep x k / 2 else 0) := by
  rw [inner_unitL2_eq_intervalIntegral]
  have hint : IntegrableOn
      (fun t ↦ h10GradL (nodalHatH10 hN hx j) t * h10ValueL (nodalHatH10 hN hx i) t)
      (Ioo (0 : ℝ) 1) volume :=
    (Lp.memLp (h10ValueL (nodalHatH10 hN hx i))).integrable_mul
      (Lp.memLp (h10GradL (nodalHatH10 hN hx j))) |>.congr
      (Eventually.of_forall fun t ↦ mul_comm _ _)
  rw [intervalIntegral_unitOpenInterval_eq_sum_cells hN hx hint]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : Ioo (x k.castSucc) (x k.succ) ⊆ (unitOpenInterval : Set ℝ) := by
    rw [coe_unitOpenInterval]
    exact Ioo_subset_Ioo (hx.isIntervalSubdivision.mem_Icc k.castSucc).1
      (hx.isIntervalSubdivision.mem_Icc k.succ).2
  have hval_k := ae_restrict_of_ae_restrict_of_subset hsub (h10ValueL_nodalHatH10_ae hN hx i)
  have hcongr :
      (fun t ↦ h10GradL (nodalHatH10 hN hx j) t * h10ValueL (nodalHatH10 hN hx i) t)
          =ᵐ[volume.restrict (Ioo (x k.castSucc) (x k.succ))]
        fun t ↦ nodalHatSlope x j k * nodalHatFun hN x i t := by
    filter_upwards [h10GradL_nodalHatH10_ae_cell hN hx j k, hval_k] with t hj hi
    rw [hj, hi]
  rw [intervalIntegral_cell_congr_ae hx k hcongr, intervalIntegral.integral_const_mul,
    integral_nodalHatFun_cell hN hx i k]

/-- Exact assembly identity for the convection matrix `C`:
`⟪h10GradL (nodalHatH10 hN hx j), h10ValueL (nodalHatH10 hN hx i)⟫_ℝ = convectionMatrix N i j`. -/
theorem inner_h10GradL_h10ValueL_nodalHatH10 {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (i j : Fin (N - 1)) :
    ⟪h10GradL (nodalHatH10 hN hx j), h10ValueL (nodalHatH10 hN hx i)⟫_ℝ =
      convectionMatrix N i j := by
  rw [inner_h10GradL_h10ValueL_nodalHatH10_aux hN hx i j]
  let kL : Fin N := ⟨i.val, by omega⟩
  let kR : Fin N := ⟨i.val + 1, by omega⟩
  have hkLR : kL ≠ kR := fun h ↦ by have := congrArg Fin.val h; dsimp [kL, kR] at this; omega
  rw [sum_two_cells_fin kL kR hkLR _ fun k h1 h2 ↦ by
    have h1' : k.val ≠ i.val := fun h ↦ h1 (Fin.ext h)
    have h2' : k.val ≠ i.val + 1 := fun h ↦ h2 (Fin.ext h)
    simp [h1', h2']]
  simp only [kL, kR, true_or, or_true, ↓reduceIte, nodalHatSlope_apply, convectionMatrix_apply]
  have hhL : meshStep x kL ≠ 0 := meshStep_ne_zero hx kL
  have hhR : meshStep x kR ≠ 0 := meshStep_ne_zero hx kR
  have hL1 : (1 / meshStep x kL) * meshStep x kL = 1 := one_div_mul_cancel hhL
  have hR1 : (1 / meshStep x kR) * meshStep x kR = 1 := one_div_mul_cancel hhR
  simp only [kL, kR] at hL1 hR1
  rcases eq_or_ne i j with rfl | hij
  · split_ifs <;> try omega
    calc (1 / meshStep x ⟨i.val, by omega⟩) * (meshStep x ⟨i.val, by omega⟩ / 2) +
          -(1 / meshStep x ⟨i.val + 1, by omega⟩) * (meshStep x ⟨i.val + 1, by omega⟩ / 2)
        = ((1 / meshStep x ⟨i.val, by omega⟩) * meshStep x ⟨i.val, by omega⟩ -
            (1 / meshStep x ⟨i.val + 1, by omega⟩) * meshStep x ⟨i.val + 1, by omega⟩) / 2 := by
          ring
      _ = (1 - 1) / 2 := by rw [hL1, hR1]
      _ = 0 := by norm_num
  · by_cases hji1 : j.val + 1 = i.val
    · rw [ite_eq_left hji1]
      split_ifs <;> try omega
      have hL1' : (1 / meshStep x ⟨i.val, by omega⟩) * meshStep x ⟨i.val, by omega⟩ = 1 := hL1
      rw [zero_mul, add_zero]
      calc -(1 / meshStep x ⟨i.val, by omega⟩) * (meshStep x ⟨i.val, by omega⟩ / 2)
          = -((1 / meshStep x ⟨i.val, by omega⟩) * meshStep x ⟨i.val, by omega⟩) / 2 := by ring
        _ = -1 / 2 := by rw [hL1']
        _ = -(1 / 2 : ℝ) := by norm_num
    · rw [ite_eq_right hji1]
      by_cases hij1 : i.val + 1 = j.val
      · rw [ite_eq_left hij1]
        split_ifs <;> try omega
        have hR1' : (1 / meshStep x ⟨i.val + 1, by omega⟩) *
            meshStep x ⟨i.val + 1, by omega⟩ = 1 := hR1
        rw [zero_mul, zero_add]
        calc (1 / meshStep x ⟨i.val + 1, by omega⟩) * (meshStep x ⟨i.val + 1, by omega⟩ / 2)
            = ((1 / meshStep x ⟨i.val + 1, by omega⟩) *
                meshStep x ⟨i.val + 1, by omega⟩) / 2 := by ring
          _ = 1 / 2 := by rw [hR1']
      · rw [ite_eq_right hij1]
        split_ifs <;> try omega
        ring

/-- Evaluation of the bilinear form `convectionDiffusionBilin ε` on a nodal expansion and a nodal
basis element gives the `i`-th entry of `systemMatrix hN x ε *ᵥ u`. -/
theorem convectionDiffusionBilin_nodalHatExpansionH10_nodalHatH10 {N : ℕ} (hN : 0 < N)
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1) (ε : ℝ)
    (u : Fin (N - 1) → ℝ) (i : Fin (N - 1)) :
    convectionDiffusionBilin ε (nodalHatExpansionH10 hN hx u) (nodalHatH10 hN hx i) =
      (systemMatrix hN x ε *ᵥ u) i := by
  rw [nodalHatExpansionH10_def, map_sum, sum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_apply, smul_eq_mul, convectionDiffusionBilin_apply,
    inner_h10GradL_nodalHatH10 hN hx i j, inner_h10GradL_h10ValueL_nodalHatH10 hN hx i j,
    systemMatrix_apply]
  ring

/-- Symmetry of the stiffness matrix `stiffnessMatrix hN x`. -/
theorem isSymm_stiffnessMatrix {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) :
    (stiffnessMatrix hN x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, stiffnessMatrix_apply]
  rcases eq_or_ne j i with rfl | hji
  · simp
  · rw [ite_eq_right hji, ite_eq_right hji.symm]
    by_cases h1 : i.val + 1 = j.val
    · have h2 : ¬ (j.val + 1 = i.val) := by omega
      simp [h1, h2]
    · by_cases h2 : j.val + 1 = i.val
      · simp [h1, h2]
      · simp [h1, h2]

/-- Skew-symmetry `(convectionMatrix N)ᵀ = -convectionMatrix N`. -/
theorem transpose_convectionMatrix_eq_neg (N : ℕ) :
    (convectionMatrix N)ᵀ = -convectionMatrix N := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, convectionMatrix_apply]
  by_cases h1 : i.val + 1 = j.val
  · have h2 : ¬ (j.val + 1 = i.val) := by omega
    simp [h1, h2]
  · by_cases h2 : j.val + 1 = i.val
    · simp [h1, h2]
    · simp [h1, h2]

/-- Quadratic form identity
`v ⬝ᵥ (stiffnessMatrix hN x *ᵥ v) = ‖h10GradL (nodalHatExpansionH10 hN hx v)‖ ^ 2`. -/
theorem dotProduct_stiffnessMatrix_mulVec {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (v : Fin (N - 1) → ℝ) :
    v ⬝ᵥ (stiffnessMatrix hN x *ᵥ v) = ‖h10GradL (nodalHatExpansionH10 hN hx v)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, nodalHatExpansionH10_def, map_sum, inner_sum]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right,
    inner_h10GradL_nodalHatH10 hN hx i j]
  ring

/-- Skew-symmetry cancellation `v ⬝ᵥ (convectionMatrix N *ᵥ v) = 0`. -/
theorem dotProduct_convectionMatrix_mulVec_self (N : ℕ) (v : Fin (N - 1) → ℝ) :
    v ⬝ᵥ (convectionMatrix N *ᵥ v) = 0 := by
  have h1 : v ⬝ᵥ ((convectionMatrix N)ᵀ *ᵥ v) = v ⬝ᵥ (convectionMatrix N *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [transpose_convectionMatrix_eq_neg, Matrix.neg_mulVec, dotProduct_neg] at h1
  linarith

/-- Positive definiteness of the stiffness matrix `stiffnessMatrix hN x` on any strict
subdivision `x` of `[0, 1]`. -/
theorem posDef_stiffnessMatrix {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) :
    (stiffnessMatrix hN x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by simpa [Matrix.isHermitian_iff_isSymm] using isSymm_stiffnessMatrix hN x) ?_
  intro v hv
  simp only [star_trivial, dotProduct_stiffnessMatrix_mulVec hN hx]
  have hne : nodalHatExpansionH10 hN hx v ≠ 0 := by
    intro h0
    rw [nodalHatExpansionH10_def] at h0
    have hli := (Fintype.linearIndependent_iff.mp (linearIndependent_nodalHatH10 hN hx)) v h0
    exact hv (funext hli)
  have hgrad_ne : h10GradL (nodalHatExpansionH10 hN hx v) ≠ 0 :=
    fun h0 ↦ hne (h10GradL_injective (h0.trans (map_zero _).symm))
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hgrad_ne)

/-- Quadratic form identity for `systemMatrix`:
`v ⬝ᵥ (systemMatrix hN x ε *ᵥ v) = ε * (v ⬝ᵥ (stiffnessMatrix hN x *ᵥ v))`. -/
theorem dotProduct_systemMatrix_mulVec {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (ε : ℝ)
    (v : Fin (N - 1) → ℝ) :
    v ⬝ᵥ (systemMatrix hN x ε *ᵥ v) = ε * (v ⬝ᵥ (stiffnessMatrix hN x *ᵥ v)) := by
  rw [systemMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_convectionMatrix_mulVec_self, add_zero, smul_eq_mul]

/-- Injectivity of `(systemMatrix hN x ε).mulVec` for `ε > 0`. -/
theorem mulVec_injective_systemMatrix {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    Function.Injective (systemMatrix hN x ε).mulVec := by
  intro u v huv
  by_contra hne
  have hdiff : (systemMatrix hN x ε).mulVec (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  have hpos := mul_pos hε ((posDef_stiffnessMatrix hN hx).dotProduct_mulVec_pos
    (sub_ne_zero.mpr hne))
  rw [star_trivial, ← dotProduct_systemMatrix_mulVec hN x ε (u - v), hdiff, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Invertibility (`IsUnit`) of the standard Galerkin FEM system matrix `systemMatrix hN x ε`
for every `ε > 0`. -/
theorem isUnit_systemMatrix {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    IsUnit (systemMatrix hN x ε) :=
  Matrix.mulVec_injective_iff_isUnit.mp (mulVec_injective_systemMatrix hN hx hε)

private lemma clm_map_sum_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (u : E) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : ι → E) :
    B u (∑ i ∈ s, c i • v i) = ∑ i ∈ s, c i * B u (v i) := by
  have h1 : B u (∑ i ∈ s, c i • v i) = ∑ i ∈ s, B u (c i • v i) := map_sum (B u) _ s
  rw [h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]

private lemma strongDual_map_sum_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : StrongDual ℝ E) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : ι → E) :
    L (∑ i ∈ s, c i • v i) = ∑ i ∈ s, c i * L (v i) := by
  have h1 : L (∑ i ∈ s, c i • v i) = ∑ i ∈ s, L (c i • v i) := map_sum L _ s
  rw [h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]

/-- Equivalence between the variational Galerkin FEM condition on `nodalHatExpansionH10 hN hx u`
and the linear algebraic system `systemMatrix hN x ε *ᵥ u = loadVector hN x`. -/
theorem isGalerkinFESolution_nodalHatExpansionH10_iff {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (ε : ℝ) (u : Fin (N - 1) → ℝ) :
    IsGalerkinFESolution hN hx ε (nodalHatExpansionH10 hN hx u) ↔
      systemMatrix hN x ε *ᵥ u = loadVector hN x := by
  constructor
  · rintro ⟨_, hvar⟩
    ext i
    rw [← convectionDiffusionBilin_nodalHatExpansionH10_nodalHatH10 hN hx ε u i,
      ← modelRhsFunctional_nodalHatH10 hN hx i]
    exact hvar (nodalHatH10 hN hx i) (nodalHatH10_mem_feSubspace hN hx i)
  · intro hsys
    refine ⟨nodalHatExpansionH10_mem_feSubspace hN hx u, fun v_h hv_h ↦ ?_⟩
    rw [eq_nodalHatExpansionH10_of_mem_feSubspace hN hx hv_h]
    change (convectionDiffusionBilin ε) (nodalHatExpansionH10 hN hx u)
        (∑ i : Fin (N - 1), h10RepL v_h (interiorNodeIcc hN hx i) • nodalHatH10 hN hx i) =
      modelRhsFunctional
        (∑ i : Fin (N - 1), h10RepL v_h (interiorNodeIcc hN hx i) • nodalHatH10 hN hx i)
    rw [clm_map_sum_eval, strongDual_map_sum_eval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [convectionDiffusionBilin_nodalHatExpansionH10_nodalHatH10 hN hx ε u i,
      modelRhsFunctional_nodalHatH10 hN hx i]
    exact congrFun hsys i

/-- The nodal coefficient vector `galerkinCoeffVec hN hx hε` solves `A u = f`. -/
theorem systemMatrix_mulVec_galerkinCoeffVec {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    systemMatrix hN x ε *ᵥ galerkinCoeffVec hN hx hε = loadVector hN x := by
  rw [← isGalerkinFESolution_nodalHatExpansionH10_iff hN hx ε,
    ← galerkinFESolution_eq_nodalHatExpansionH10 hN hx hε]
  exact isGalerkinFESolution_galerkinFESolution hN hx hε

/-- Existence and uniqueness of the solution to `systemMatrix hN x ε *ᵥ u = loadVector hN x`. -/
theorem existsUnique_mulVec_systemMatrix_eq_loadVector {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∃! u : Fin (N - 1) → ℝ, systemMatrix hN x ε *ᵥ u = loadVector hN x :=
  ⟨galerkinCoeffVec hN hx hε, systemMatrix_mulVec_galerkinCoeffVec hN hx hε,
    fun _ hu ↦ mulVec_injective_systemMatrix hN hx hε
      (hu.trans (systemMatrix_mulVec_galerkinCoeffVec hN hx hε).symm)⟩

/-- For `2 ≤ N`, the Galerkin nodal vector `galerkinCoeffVec hN hx hε` is nonzero. -/
theorem galerkinCoeffVec_ne_zero {N : ℕ} (hN2 : 2 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    galerkinCoeffVec (Nat.zero_lt_of_lt hN2) hx hε ≠ 0 := by
  intro h0
  let hN := Nat.zero_lt_of_lt hN2
  have hsys := systemMatrix_mulVec_galerkinCoeffVec hN hx hε
  rw [h0, Matrix.mulVec_zero] at hsys
  let i0 : Fin (N - 1) := ⟨0, by omega⟩
  have hf := congrFun hsys i0
  rw [Pi.zero_apply, loadVector_apply] at hf
  have hpos : 0 < (meshStep x ⟨0, by omega⟩ + meshStep x ⟨1, by omega⟩) / 2 :=
    half_pos (add_pos (meshStep_pos hx _) (meshStep_pos hx _))
  linarith

/-- For `2 ≤ N`, the Galerkin finite element solution `galerkinFESolution hN hx hε` is nonzero. -/
theorem galerkinFESolution_ne_zero {N : ℕ} (hN2 : 2 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) :
    galerkinFESolution (Nat.zero_lt_of_lt hN2) hx hε ≠ 0 := by
  intro h0
  apply galerkinCoeffVec_ne_zero hN2 hx hε
  ext i
  rw [galerkinCoeffVec_apply, h0, map_zero, ContinuousMap.zero_apply, Pi.zero_apply]

end GalerkinFEM

end Papers.arxiv_2405_06488

end
