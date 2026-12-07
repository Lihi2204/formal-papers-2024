module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Grekas, Charalambos G. Makridakis,
   "Deep Ritz-Finite Element methods: Neural Network Methods trained with Finite Elements",
   arXiv:2409.08362 (v4), https://arxiv.org/abs/2409.08362, DOI:
   https://doi.org/10.1016/j.cma.2025.117798. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
public import Papers.arxiv_2409_08362.NodalStability

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Concrete 1D P₁ Nodal Stability, Mass Identity, and Support Shrinking Witness

Concrete 1D `P_1` verification on `unitIntervalOpen = (0, 1)` (`unitIntervalLagrangeFE N`) of the
nodal-to-`L^2` stability and shrinking-support hypotheses of Proposition 2.1 and Theorem 2.1 in
Section 2.2 of `DeepRitz_FE.tex` (`arXiv:2409.08362v4`):

- `integral_unitIntervalLagrangeFE_basis`: exact integral `1 / (N + 1)` of each interior hat basis
  function on `(0, 1)`.
- `norm_value_interpW1p_unitIntervalLagrangeFE_sq`: exact `L^2(0, 1)` norm-squared identity in terms
  of the tridiagonal mass matrix `Matrix.poissonP1Mass N`.
- `hasNodalL1ToL2Bound_unitIntervalLagrangeFE`: uniform `HasNodalL1ToL2Bound` with constant
  `\sqrt 3`.
- `unitIntervalNodalSupport`: explicit nodal support patches `[x_i, x_{i+2}]`.
- `diam_unitIntervalNodalSupport_le`, `tendsto_unitIntervalSupportBound`: support diameter bound
  `2 / (N + 1) \to 0`.

## Main declarations

- `setIntegral_unitIntervalOpen_eq_intervalIntegral`
- `integral_unitIntervalLagrangeFE_basis`
- `norm_value_interpW1p_unitIntervalLagrangeFE_sq`
- `hasNodalL1ToL2Bound_unitIntervalLagrangeFE`
- `unitIntervalNodalSupport`
- `diam_unitIntervalNodalSupport_le`
- `tendsto_unitIntervalSupportBound`

## Source correspondence

- Instantiates the nodal stability and shrinking-support assumptions of Proposition 2.1
  (`\label{Prop:EquicoercivityofE(2)}`) and Theorem 2.1 (`\label{Thrm:Gamma_funct}`) in Section 2.2
  of `DeepRitz_FE.tex`.

## Formalization notes

None (explicitly verifies the sharp `\sqrt 3` constant for 1D `P_1` elements).
-/

public section

namespace Papers.arxiv_2409_08362

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Matrix NNReal Topology

/-! ### Concrete 1D P₁ Nodal-to-L² Stability and Support Shrinking -/

section ConcreteNodalWitness

private noncomputable def euclid1MeasEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

/-- Reduction of a set integral over `unitIntervalOpen = (0, 1) \subset \R^1` to an interval
integral `\int_0^1 g(t) dt`. -/
theorem setIntegral_unitIntervalOpen_eq_intervalIntegral (g : ℝ → ℝ) :
    ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))), g (x 0) =
      ∫ t in (0 : ℝ)..1, g t := by
  have hmp : MeasurePreserving euclid1MeasEquiv volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have hpre : euclid1MeasEquiv ⁻¹' Ioo (0 : ℝ) 1 =
      (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) := by
    ext x; change x 0 ∈ Ioo (0 : ℝ) 1 ↔ _; rw [SetLike.mem_coe, mem_unitIntervalOpen_iff]
  have hres := hmp.setIntegral_preimage_emb euclid1MeasEquiv.measurableEmbedding g (Ioo (0 : ℝ) 1)
  have hpt : (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (euclid1MeasEquiv x)) = fun x ↦ g (x 0) := rfl
  rwa [hpre, hpt, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    at hres

private lemma integral_hatBasisFun_unit (N : ℕ) (i : Fin N) :
    ∫ t in (0 : ℝ)..1, Real.hatBasisFun 0 1 (N + 1) (i.1 + 1) t = 1 / ((N : ℝ) + 1) := by
  let xN := Real.uniformMeshNode 0 1 (N + 1)
  let h : ℝ := Real.uniformMeshStep 0 1 (N + 1)
  have hh_eq : h = 1 / ((N : ℝ) + 1) := by
    change Real.uniformMeshStep 0 1 (N + 1) = _; rw [Real.uniformMeshStep_def]; simp
  have hh_pos : 0 < h := Real.uniformMeshStep_pos zero_lt_one (Nat.succ_pos N)
  have hh_ne : h ≠ 0 := hh_pos.ne'
  have hint : IntervalIntegrable (Real.hatBasisFun 0 1 (N + 1) (i.1 + 1)) volume 0 1 :=
    (Real.continuous_hatBasisFun 0 1 (N + 1) (i.1 + 1)).intervalIntegrable 0 1
  have hmem : ∀ r ≤ N + 1, xN r ∈ uIcc (0 : ℝ) 1 := fun r hr ↦ by
    rw [uIcc_of_le zero_le_one]
    exact ⟨(Real.uniformMeshNode_zero 0 1 (N + 1)).symm.trans_le
        (Real.uniformMeshNode_mono zero_le_one (N + 1) (Nat.zero_le r)),
      (Real.uniformMeshNode_mono zero_le_one (N + 1) hr).trans_eq
        (Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N))⟩
  have hsub {a b : ℝ} (ha : a ∈ uIcc (0 : ℝ) 1) (hb : b ∈ uIcc (0 : ℝ) 1) :
      IntervalIntegrable (Real.hatBasisFun 0 1 (N + 1) (i.1 + 1)) volume a b :=
    hint.mono_set (uIcc_subset_uIcc ha hb)
  have hzL : ∫ t in (0 : ℝ)..xN i.1, Real.hatBasisFun 0 1 (N + 1) (i.1 + 1) t = 0 := by
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le ((Real.uniformMeshNode_zero 0 1 (N + 1)).symm.trans_le
      (Real.uniformMeshNode_mono zero_le_one (N + 1) (Nat.zero_le i.1)))] at ht
    exact Real.hatBasisFun_eq_zero_of_le_pred zero_lt_one (Nat.succ_pos N) (Nat.succ_pos i.1) ht.2
  have hzR : ∫ t in xN (i.1 + 2)..1, Real.hatBasisFun 0 1 (N + 1) (i.1 + 1) t = 0 := by
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le ((Real.uniformMeshNode_mono zero_le_one (N + 1) (by omega)).trans_eq
      (Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N)))] at ht
    exact Real.hatBasisFun_eq_zero_of_succ_le zero_lt_one (Nat.succ_pos N) (i.1 + 1) ht.1
  have hL : ∫ t in xN i.1..xN (i.1 + 1), Real.hatBasisFun 0 1 (N + 1) (i.1 + 1) t = h / 2 := by
    have hdiff : xN (i.1 + 1) - xN i.1 = h := Real.uniformMeshNode_succ_sub 0 1 (N + 1) i.1
    rw [intervalIntegral.integral_congr (g := fun t ↦ (t - xN i.1) / h) fun t ht ↦ by
        rw [uIcc_of_le (Real.uniformMeshNode_mono zero_le_one (N + 1) (Nat.le_succ i.1))] at ht
        rw [Real.hatBasisFun_def, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2),
          show 1 - (xN (i.1 + 1) - t) / h = (t - xN i.1) / h by
            rw [eq_div_iff hh_ne]; linarith [div_mul_cancel₀ (xN (i.1 + 1) - t) hh_ne],
          max_eq_right (div_nonneg (sub_nonneg.mpr ht.1) hh_pos.le)],
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ (t - xN i.1) ^ 2 / (2 * h))
        (fun t _ ↦ by
          convert (((hasDerivAt_id' t).sub_const (xN i.1)).pow 2).div_const (2 * h) using 1
          norm_num; field_simp [hh_ne])
        ((by fun_prop : Continuous fun t ↦ (t - xN i.1) / h).intervalIntegrable _ _),
      hdiff, sub_self, zero_pow two_ne_zero, zero_div, sub_zero]
    field_simp [hh_ne]
  have hR : ∫ t in xN (i.1 + 1)..xN (i.1 + 2), Real.hatBasisFun 0 1 (N + 1) (i.1 + 1) t =
      h / 2 := by
    have hdiff : xN (i.1 + 2) - xN (i.1 + 1) = h :=
      Real.uniformMeshNode_succ_sub 0 1 (N + 1) (i.1 + 1)
    rw [intervalIntegral.integral_congr (g := fun t ↦ (xN (i.1 + 2) - t) / h) fun t ht ↦ by
        rw [uIcc_of_le (Real.uniformMeshNode_mono zero_le_one (N + 1)
          (Nat.le_succ (i.1 + 1)))] at ht
        rw [Real.hatBasisFun_def, abs_of_nonneg (sub_nonneg.mpr ht.1),
          show 1 - (t - xN (i.1 + 1)) / h = (xN (i.1 + 2) - t) / h by
            rw [eq_div_iff hh_ne]; linarith [div_mul_cancel₀ (t - xN (i.1 + 1)) hh_ne],
          max_eq_right (div_nonneg (sub_nonneg.mpr ht.2) hh_pos.le)],
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t ↦ -((xN (i.1 + 2) - t) ^ 2) / (2 * h))
        (fun t _ ↦ by
          convert ((((hasDerivAt_id' t).const_sub (xN (i.1 + 2))).pow 2).neg).div_const
            (2 * h) using 1
          norm_num; field_simp [hh_ne])
        ((by fun_prop : Continuous fun t ↦ (xN (i.1 + 2) - t) / h).intervalIntegrable _ _),
      sub_self, zero_pow two_ne_zero, neg_zero, zero_div, zero_sub, hdiff]
    field_simp [hh_ne]
  have hi0 := hmem i.1 (by omega)
  have hi1 := hmem (i.1 + 1) (by omega)
  have hi2 := hmem (i.1 + 2) (by omega)
  rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hsub left_mem_uIcc hi0).trans (hsub hi0 hi1) |>.trans (hsub hi1 hi2))
      (hsub hi2 right_mem_uIcc),
    ← intervalIntegral.integral_add_adjacent_intervals
      ((hsub left_mem_uIcc hi0).trans (hsub hi0 hi1)) (hsub hi1 hi2),
    ← intervalIntegral.integral_add_adjacent_intervals (hsub left_mem_uIcc hi0) (hsub hi0 hi1),
    hzL, hL, hR, hzR]
  linarith [hh_eq]

/-- Exact integral of each uniform-mesh `P_1` interior basis function on `unitIntervalOpen`. -/
theorem integral_unitIntervalLagrangeFE_basis (N : ℕ) (i : Fin N) :
    ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))),
        (unitIntervalLagrangeFE N).basis i x = 1 / ((N : ℝ) + 1) := by
  rw [show (fun x ↦ (unitIntervalLagrangeFE N).basis i x) =
      fun x ↦ Real.hatBasisFun 0 1 (N + 1) (i.1 + 1) (x 0) from
      funext fun x ↦ unitIntervalLagrangeFE_basis N i x,
    setIntegral_unitIntervalOpen_eq_intervalIntegral]
  exact integral_hatBasisFun_unit N i

/-- Exact `L^2(unitIntervalOpen)` norm-squared of `(unitIntervalLagrangeFE N).interpW1p v` via
`Matrix.poissonP1Mass N`. -/
theorem norm_value_interpW1p_unitIntervalLagrangeFE_sq (N : ℕ)
    (v : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ‖TauCeti.W1p.value ((unitIntervalLagrangeFE N).interpW1p isBounded_unitIntervalOpen
        (hasLipschitzBasisOn_unitIntervalLagrangeFE N) v)‖ ^ 2 =
      dotProduct (fun i : Fin N ↦ v ((unitIntervalLagrangeFE N).dofNode i))
        (Matrix.poissonP1Mass N *ᵥ (fun i : Fin N ↦ v ((unitIntervalLagrangeFE N).dofNode i))) := by
  let S := unitIntervalLagrangeFE N
  let c : Fin N → ℝ := fun i ↦ v (S.dofNode i)
  let φ : Fin N → ℝ → ℝ := fun i ↦ Real.hatBasisFun 0 1 (N + 1) (i.1 + 1)
  have hval_sq :
      ‖TauCeti.W1p.value (S.interpW1p isBounded_unitIntervalOpen
          (hasLipschitzBasisOn_unitIntervalLagrangeFE N) v)‖ ^ 2 =
        ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))), (S.interp v x) ^ 2 := by
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
    exact integral_congr_ae <| (S.value_interpW1p_ae isBounded_unitIntervalOpen
      (hasLipschitzBasisOn_unitIntervalLagrangeFE N) v).mono fun _ hx ↦ by dsimp only; rw [hx]
  rw [hval_sq, show (fun x : EuclideanSpace ℝ (Fin 1) ↦ (S.interp v x) ^ 2) =
      fun x ↦ (∑ i : Fin N, c i * φ i (x 0)) ^ 2 from funext fun x ↦ by
      rw [LagrangeFESpace.interp_def]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [unitIntervalLagrangeFE_basis],
    setIntegral_unitIntervalOpen_eq_intervalIntegral (fun t ↦ (∑ i : Fin N, c i * φ i t) ^ 2)]
  have hint_ij : ∀ i j : Fin N,
      IntervalIntegrable (fun t ↦ (c i * c j) * (φ i t * φ j t)) volume 0 1 := fun i j ↦
    (continuous_const.mul ((Real.continuous_hatBasisFun 0 1 (N + 1) (i.1 + 1)).mul
      (Real.continuous_hatBasisFun 0 1 (N + 1) (j.1 + 1)))).intervalIntegrable 0 1
  have hint_i : ∀ i : Fin N,
      IntervalIntegrable (fun t ↦ ∑ j : Fin N, (c i * c j) * (φ i t * φ j t)) volume 0 1 :=
    fun i ↦ by
      rw [show (fun t ↦ ∑ j : Fin N, c i * c j * (φ i t * φ j t)) =
        ∑ j : Fin N, fun t ↦ c i * c j * (φ i t * φ j t) from
        funext fun t ↦ (Finset.sum_apply t Finset.univ
          (fun j s ↦ c i * c j * (φ i s * φ j s))).symm]
      exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_ij i j
  rw [show (fun t : ℝ ↦ (∑ i : Fin N, c i * φ i t) ^ 2) =
      fun t ↦ ∑ i : Fin N, ∑ j : Fin N, (c i * c j) * (φ i t * φ j t) from funext fun t ↦ by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
    intervalIntegral.integral_finsetSum fun i _ ↦ hint_i i]
  simp_rw [intervalIntegral.integral_finsetSum fun j _ ↦ hint_ij _ j,
    intervalIntegral.integral_const_mul]
  rw [show (∑ i : Fin N, ∑ j : Fin N, (c i * c j) * ∫ t in (0 : ℝ)..1, φ i t * φ j t) =
      ‖∑ j : Fin N, c j • MeasureTheory.unitP1HatL2 N j‖ ^ 2 by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_left, inner_smul_right, MeasureTheory.unitP1HatL2_def,
        MeasureTheory.unitP1HatL2_def, MeasureTheory.inner_toLp_unitInterval, conj_trivial]
      dsimp only [φ]
      ring,
    MeasureTheory.norm_sum_smul_unitP1HatL2_sq N c]

/-- Uniform-in-`N` nodal-to-`L^2` stability `HasNodalL1ToL2Bound` with explicit constant `\sqrt 3`
for the 1D `P_1` space `unitIntervalLagrangeFE N` on `unitIntervalOpen = (0, 1)`. -/
theorem hasNodalL1ToL2Bound_unitIntervalLagrangeFE (N : ℕ) :
    HasNodalL1ToL2Bound isBounded_unitIntervalOpen (unitIntervalLagrangeFE N)
      (hasLipschitzBasisOn_unitIntervalLagrangeFE N) (Real.sqrt 3) := by
  rw [hasNodalL1ToL2Bound_iff]
  refine ⟨Real.sqrt_pos.mpr (by norm_num), fun g ↦ ?_⟩
  let S := unitIntervalLagrangeFE N
  let hLip := hasLipschitzBasisOn_unitIntervalLagrangeFE N
  let c : Fin N → ℝ := fun i ↦ g (S.dofNode i)
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hLHS : (∑ i : Fin N, |g (S.dofNode i)| *
        ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))), |S.basis i x|) =
      (1 / ((N : ℝ) + 1)) * ∑ i : Fin N, |c i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpos : ∀ x, |S.basis i x| = S.basis i x := fun x ↦ by
      rw [unitIntervalLagrangeFE_basis]
      exact abs_of_nonneg (Real.hatBasisFun_nonneg 0 1 (N + 1) (i.1 + 1) (x 0))
    simp_rw [hpos]
    rw [integral_unitIntervalLagrangeFE_basis N i]
    ring
  have hcs : (∑ i : Fin N, |c i|) ^ 2 ≤ (N : ℝ) * dotProduct c c := by
    simpa [dotProduct, sq, sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin N)) (fun _ ↦ (1 : ℝ)) (fun i ↦ |c i|)
  have hriesz : ((1 / ((N : ℝ) + 1)) * ∑ i : Fin N, |c i|) ^ 2 ≤
      3 * ‖TauCeti.W1p.value (S.interpW1p isBounded_unitIntervalOpen hLip g)‖ ^ 2 := by
    rw [norm_value_interpW1p_unitIntervalLagrangeFE_sq N g]
    calc ((1 / ((N : ℝ) + 1)) * ∑ i : Fin N, |c i|) ^ 2
        = (1 / ((N : ℝ) + 1)) ^ 2 * (∑ i : Fin N, |c i|) ^ 2 := mul_pow _ _ 2
      _ ≤ (1 / ((N : ℝ) + 1)) ^ 2 * ((N : ℝ) * dotProduct c c) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ (1 / ((N : ℝ) + 1)) * dotProduct c c := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (c i))
          calc (1 / ((N : ℝ) + 1)) ^ 2 * (N : ℝ)
              ≤ (1 / ((N : ℝ) + 1)) ^ 2 * ((N : ℝ) + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = 1 / ((N : ℝ) + 1) := by field_simp [hN1.ne']
      _ = 3 * ((1 / (3 * ((N : ℝ) + 1))) * dotProduct c c) := by field_simp [hN1.ne']
      _ ≤ 3 * dotProduct c (Matrix.poissonP1Mass N *ᵥ c) :=
          mul_le_mul_of_nonneg_left (Matrix.mass_riesz_lower_poissonP1Mass N c) (by norm_num)
  have hsqrt_le : (1 / ((N : ℝ) + 1)) * ∑ i : Fin N, |c i| ≤
      Real.sqrt 3 * ‖TauCeti.W1p.value (S.interpW1p isBounded_unitIntervalOpen hLip g)‖ := by
    have hsq := Real.sqrt_le_sqrt hriesz
    rwa [Real.sqrt_sq (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq (norm_nonneg _)] at hsq
  rw [hLHS, volume_unitIntervalOpen, ENNReal.toReal_one, Real.one_rpow, mul_one]
  exact hsqrt_le

/-- Nodal support family for `unitIntervalLagrangeFE N`: the hat basis function at interior
node `i` is supported on `[x_i, x_{i+2}] \subset [0, 1]`. -/
noncomputable def unitIntervalNodalSupport (N : ℕ) :
    NodalSupportFamily (unitIntervalLagrangeFE N) unitIntervalOpen where
  supp i := {x : EuclideanSpace ℝ (Fin 1) |
    x 0 ∈ Icc (Real.uniformMeshNode 0 1 (N + 1) i.1)
      (Real.uniformMeshNode 0 1 (N + 1) (i.1 + 2))}
  dof_mem i := by
    simp only [Set.mem_ofPred_eq, unitIntervalLagrangeFE_dofNode, mem_Icc]
    exact ⟨Real.uniformMeshNode_mono zero_le_one (N + 1) (Nat.le_succ i.1),
      Real.uniformMeshNode_mono zero_le_one (N + 1) (Nat.le_succ (i.1 + 1))⟩
  supp_subset i x hx := by
    rw [closure_unitIntervalOpen]
    change x 0 ∈ Icc (0 : ℝ) 1
    have h0 : (0 : ℝ) ≤ Real.uniformMeshNode 0 1 (N + 1) i.1 :=
      (Real.uniformMeshNode_zero 0 1 (N + 1)).symm.trans_le
        (Real.uniformMeshNode_mono zero_le_one (N + 1) (Nat.zero_le i.1))
    have h1 : Real.uniformMeshNode 0 1 (N + 1) (i.1 + 2) ≤ 1 :=
      (Real.uniformMeshNode_mono zero_le_one (N + 1) (show i.1 + 2 ≤ N + 1 by omega)).trans_eq
        (Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N))
    exact ⟨h0.trans hx.1, hx.2.trans h1⟩
  eq_zero_of_not_mem i x _ hx := by
    rw [unitIntervalLagrangeFE_basis]
    have hnot : ¬ (Real.uniformMeshNode 0 1 (N + 1) i.1 ≤ x 0 ∧
        x 0 ≤ Real.uniformMeshNode 0 1 (N + 1) (i.1 + 2)) := hx
    rw [not_and_or] at hnot
    rcases hnot with hL | hR
    · refine Real.hatBasisFun_eq_zero_of_le_pred zero_lt_one (Nat.succ_pos N) (Nat.succ_pos i.1) ?_
      simpa [Nat.add_sub_cancel] using (not_le.mp hL).le
    · refine Real.hatBasisFun_eq_zero_of_succ_le zero_lt_one (Nat.succ_pos N) (i.1 + 1) ?_
      exact (not_le.mp hR).le

/-- Every support patch of `unitIntervalNodalSupport N` has diameter at most `2 / (N + 1) \to 0`. -/
theorem diam_unitIntervalNodalSupport_le (N : ℕ) (i : Fin N) :
    Metric.diam ((unitIntervalNodalSupport N).supp i) ≤ 2 / ((N : ℝ) + 1) := by
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
  have hwidth : Real.uniformMeshNode 0 1 (N + 1) (i.1 + 2) -
      Real.uniformMeshNode 0 1 (N + 1) i.1 = 2 / ((N : ℝ) + 1) := by
    have h1 := Real.uniformMeshNode_succ_sub 0 1 (N + 1) i.1
    have h2 := Real.uniformMeshNode_succ_sub 0 1 (N + 1) (i.1 + 1)
    rw [Real.uniformMeshStep_def, sub_zero, Nat.cast_add, Nat.cast_one] at h1 h2
    calc Real.uniformMeshNode 0 1 (N + 1) (i.1 + 2) - Real.uniformMeshNode 0 1 (N + 1) i.1
        = (Real.uniformMeshNode 0 1 (N + 1) (i.1 + 1 + 1) -
            Real.uniformMeshNode 0 1 (N + 1) (i.1 + 1)) +
          (Real.uniformMeshNode 0 1 (N + 1) (i.1 + 1) -
            Real.uniformMeshNode 0 1 (N + 1) i.1) := by ring
      _ = 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := by rw [h2, h1]
      _ = 2 / ((N : ℝ) + 1) := by ring
  have hdist : dist x y = |x 0 - y 0| := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [Real.sqrt_sq_eq_abs]
  rw [hdist, abs_le]
  exact ⟨by linarith [hx.1, hy.2, hwidth], by linarith [hx.2, hy.1, hwidth]⟩

/-- The support diameter bound `2 / (N + 1)` vanishes as `N \to \infty`. -/
theorem tendsto_unitIntervalSupportBound :
    Filter.Tendsto (fun N : ℕ ↦ (2 : ℝ) / ((N : ℝ) + 1)) Filter.atTop (nhds 0) := by
  have h : (fun N : ℕ ↦ (2 : ℝ) / ((N : ℝ) + 1)) = fun N : ℕ ↦ 2 * (1 / ((N : ℝ) + 1)) := by
    ext N; ring
  rw [h, show (0 : ℝ) = 2 * 0 by ring]
  exact tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat

end ConcreteNodalWitness

end Papers.arxiv_2409_08362
