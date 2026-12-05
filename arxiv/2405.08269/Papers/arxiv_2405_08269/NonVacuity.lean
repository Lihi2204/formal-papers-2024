module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinian Jin, "On saturation of the
   discrepancy principle for nonlinear Tikhonov regularization in Hilbert spaces",
   arXiv:2405.08269, https://arxiv.org/abs/2405.08269. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2405_08269.Defs
public import Papers.arxiv_2405_08269.Saturation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Joint Non-Vacuity Witness on `ℓ²(ℕ, ℝ)`

This module instantiates all hypotheses of the main saturation theorems of `arXiv:2405.08269`
(`saturation_of_rangeCondition`, `saturation_compact_infiniteRank`, and
`saturation_of_lipschitzFDeriv`) simultaneously on a concrete infinite-dimensional separable real
Hilbert space `H := lp (fun _ : ℕ ↦ ℝ) 2` with a genuinely nonlinear operator
`nonlinTestOp x = l2DiagInv x + (1 / 12 : ℝ) • (⟪e0, x⟫ ^ 3 • e0)` and
`xDag = lp.single 2 0 1 ≠ 0 = xStar`.

## Main declarations

* `Papers.arxiv_2405_08269.SeqL2`: the separable real sequence Hilbert space `ℓ²(ℕ, ℝ)`.
* `Papers.arxiv_2405_08269.l2DiagInv`: the compact injective self-adjoint diagonal operator
  `x ↦ (fun n ↦ (1 / ((n : ℝ) + 1)) * x n)` on `SeqL2`.
* `Papers.arxiv_2405_08269.nonlinTestOp` and `Papers.arxiv_2405_08269.nonlinTestFDeriv`:
  concrete nonlinear forward operator and its Fréchet derivative on `SeqL2`.
* `Papers.arxiv_2405_08269.joint_nonvacuity_witness`: proof that
  `(nonlinTestOp, nonlinTestFDeriv)` jointly satisfies `IsMinNormSolution`,
  `SatisfiesRangeCondition`, `SatisfiesImageCondition`, `SatisfiesLipschitzFDeriv`,
  `IsCompactOperator (nonlinTestFDeriv xDag)`, infinite-dimensional range, and the source
  condition `xDag - xStar = (nonlinTestFDeriv xDag).adjoint u` with
  `u ∈ (ker (nonlinTestFDeriv xDag).adjoint)ᗮ` and `1 * ‖u‖ < 1`, while `xDag ≠ xStar`.
* `Papers.arxiv_2405_08269.joint_nonvacuity_regularization_witness`: existence of a global
  Tikhonov minimizer map `xReg : ℝ → SeqL2 → SeqL2`, a Morozov discrepancy principle rule
  `alphaDP` (Rule 1, `tau = 2`), and a sequential discrepancy principle rule `alphaSDP`
  (Rule 2, `tau = 2`, `alpha0 = 1`, `gamma = 1 / 2`) for `nonlinTestOp`, neither achieving
  `HasUniformRateLittleOSqrt`.

## Source correspondence

* Concrete infinite-dimensional Hilbert-space instantiation verifying joint consistency of
  Assumptions 1–3, spectral accumulation, the source condition, global Tikhonov minimizers, and
  Rules 1–2 in Theorems 1, 2, and 4 of `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_08269

open Filter Topology
open scoped InnerProductSpace lp

section L2DiagonalOperator

/-- The separable real sequence Hilbert space `ℓ²(ℕ, ℝ)` used for the joint non-vacuity
witness. -/
abbrev SeqL2 := lp (fun _ : ℕ ↦ ℝ) 2

private theorem seqL2_norm_sq (x : SeqL2) : ‖x‖ ^ 2 = ∑' n : ℕ, (x n) ^ 2 := by
  have h2 : (2 : ℝ) = (2 : ENNReal).toReal := by norm_num
  rw [← Real.rpow_two, h2, lp.norm_rpow_eq_tsum (p := 2) (by norm_num)]
  simp [ENNReal.toReal_ofNat]

private theorem seqL2_summable_sq (x : SeqL2) : Summable (fun n : ℕ ↦ (x n) ^ 2) := by
  simpa [ENNReal.toReal_ofNat] using x.2.summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)

private noncomputable def l2CoordCLM (n : ℕ) : SeqL2 →L[ℝ] ℝ :=
  (innerSL ℝ (lp.single 2 n (1 : ℝ))).comp (1 : SeqL2 →L[ℝ] SeqL2)

private theorem l2CoordCLM_apply (n : ℕ) (x : SeqL2) : l2CoordCLM n x = x n := by
  simp [l2CoordCLM, innerSL_apply_apply, lp.inner_single_left]

private theorem l2DiagInv_memℓp (x : SeqL2) :
    Memℓp (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * x n) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  refine (seqL2_summable_sq x).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ ?_
  have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsq : (1 / ((n : ℝ) + 1)) ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (x n)]

/-- The compact injective self-adjoint diagonal operator `x ↦ (n ↦ (1 / (n + 1)) * x n)` on
`lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def l2DiagInv : SeqL2 →L[ℝ] SeqL2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ (1 / ((n : ℝ) + 1)) * x n, l2DiagInv_memℓp x⟩
      map_add' := fun x y ↦ by
        ext n
        change (1 / ((n : ℝ) + 1)) * (x n + y n) =
          (1 / ((n : ℝ) + 1)) * x n + (1 / ((n : ℝ) + 1)) * y n
        ring
      map_smul' := fun r x ↦ by
        ext n
        change (1 / ((n : ℝ) + 1)) * (r * x n) = r * ((1 / ((n : ℝ) + 1)) * x n)
        ring }
    1 fun x ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), seqL2_norm_sq, seqL2_norm_sq]
      refine (seqL2_summable_sq _).tsum_mono (seqL2_summable_sq x) fun n ↦ ?_
      change ((1 / ((n : ℝ) + 1)) * x n) ^ 2 ≤ (x n) ^ 2
      have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hsq : (1 / ((n : ℝ) + 1)) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (x n)]

@[simp]
theorem l2DiagInv_apply (x : SeqL2) (n : ℕ) :
    l2DiagInv x n = (1 / ((n : ℝ) + 1)) * x n := by
  simp [l2DiagInv, LinearMap.mkContinuous_apply]

@[simp]
theorem l2DiagInv_single (k : ℕ) (c : ℝ) :
    l2DiagInv (lp.single 2 k c) = ((1 / ((k : ℝ) + 1)) * c) • lp.single 2 k (1 : ℝ) := by
  ext n
  simp only [l2DiagInv_apply, lp.coeFn_single, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h : n = k
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

theorem l2DiagInv_injective : Function.Injective l2DiagInv := by
  intro x y hxy
  ext n
  have h1 : (1 / ((n : ℝ) + 1)) * x n = (1 / ((n : ℝ) + 1)) * y n :=
    congrArg (fun z : SeqL2 ↦ z n) hxy
  have hpos : (1 / ((n : ℝ) + 1)) ≠ 0 := by positivity
  exact mul_left_cancel₀ hpos h1

theorem isSelfAdjoint_l2DiagInv : IsSelfAdjoint l2DiagInv := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, lp.inner_eq_tsum, l2DiagInv_apply,
    RCLike.inner_apply, conj_trivial]
  refine tsum_congr fun n ↦ ?_
  ring

theorem not_finiteDimensional_range_l2DiagInv :
    ¬ FiniteDimensional ℝ (LinearMap.range (l2DiagInv : SeqL2 →ₗ[ℝ] SeqL2)) := by
  intro hfin
  set d := Module.finrank ℝ (LinearMap.range (l2DiagInv : SeqL2 →ₗ[ℝ] SeqL2))
  let f : Fin (d + 1) → LinearMap.range (l2DiagInv : SeqL2 →ₗ[ℝ] SeqL2) :=
    fun k ↦ ⟨lp.single 2 k.1 (1 : ℝ), ⟨lp.single 2 k.1 ((k.1 : ℝ) + 1), by
      have hsingle := l2DiagInv_single k.1 ((k.1 : ℝ) + 1)
      have hne : ((k.1 : ℝ) + 1) ≠ 0 := by positivity
      rw [one_div_mul_cancel hne, one_smul] at hsingle
      exact hsingle⟩⟩
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have h1 := congrArg (fun v : LinearMap.range (l2DiagInv : SeqL2 →ₗ[ℝ] SeqL2) ↦ v.1 k.1) hg
    simp only [Submodule.coe_sum, lp.coeFn_sum, Finset.sum_apply,
      Submodule.coe_smul_of_tower, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, f,
      lp.coeFn_single, ZeroMemClass.coe_zero] at h1
    rw [Finset.sum_eq_single k] at h1
    · simpa [Pi.single_eq_same] using h1
    · intro j _ hjk
      have hne : (k : ℕ) ≠ (j : ℕ) := fun h ↦ hjk (Fin.ext h.symm)
      simp [Pi.single_eq_of_ne hne]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  have hcard := hli.fintype_card_le_finrank
  simp [d] at hcard

private noncomputable def l2RankOne (k : ℕ) : SeqL2 →L[ℝ] SeqL2 :=
  (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 k).comp
    ((1 / ((k : ℝ) + 1)) • l2CoordCLM k)

private theorem l2RankOne_apply (k : ℕ) (x : SeqL2) (n : ℕ) :
    l2RankOne k x n = if n = k then (1 / ((k : ℝ) + 1)) * x k else 0 := by
  simp only [l2RankOne, ContinuousLinearMap.comp_apply, smul_apply,
    l2CoordCLM_apply, lp.singleContinuousLinearMap_apply, lp.coeFn_single, smul_eq_mul]
  by_cases h : n = k
  · subst h
    simp
  · simp [h]

private theorem isCompactOperator_l2RankOne (k : ℕ) : IsCompactOperator (l2RankOne k) :=
  (isCompactOperator_of_locallyCompactSpace_dom
    ((1 / ((k : ℝ) + 1)) • l2CoordCLM k)).clm_comp
    (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 k)

theorem isCompactOperator_l2DiagInv : IsCompactOperator l2DiagInv := by
  let S : ℕ → SeqL2 →L[ℝ] SeqL2 := fun N ↦ ∑ k ∈ Finset.range N, l2RankOne k
  have hS_comp : ∀ N : ℕ, IsCompactOperator (S N) := fun N ↦
    Submodule.sum_mem (compactOperator (RingHom.id ℝ) SeqL2 SeqL2) fun k _ ↦
      isCompactOperator_l2RankOne k
  have hS_norm : ∀ N : ℕ, ‖l2DiagInv - S N‖ ≤ 1 / ((N : ℝ) + 1) := by
    intro N
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hcoeff (n : ℕ) :
        (l2DiagInv - S N) x n = if n < N then 0 else (1 / ((n : ℝ) + 1)) * x n := by
      simp only [sub_apply, lp.coeFn_sub, Pi.sub_apply, l2DiagInv_apply, S,
        sum_apply, lp.coeFn_sum, Finset.sum_apply, l2RankOne_apply]
      split_ifs with hn
      · rw [Finset.sum_eq_single n]
        · simp
        · intro k _ hkn
          simp [Ne.symm hkn]
        · intro hmem
          exact False.elim (hmem (Finset.mem_range.2 hn))
      · rw [Finset.sum_eq_zero, sub_zero]
        intro k hk
        have hnk : n ≠ k := by
          intro h
          subst h
          exact hn (Finset.mem_range.1 hk)
        simp [hnk]
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), seqL2_norm_sq, mul_pow, seqL2_norm_sq,
      ← tsum_mul_left]
    refine (seqL2_summable_sq _).tsum_mono ((seqL2_summable_sq x).mul_left _) fun n ↦ ?_
    dsimp only
    rw [hcoeff n]
    split_ifs with hn
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      have hN_le : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by
        have : N ≤ n := Nat.not_lt.1 hn
        exact_mod_cast Nat.add_le_add_right this 1
      have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hN_le
      have hsq : (1 / ((n : ℝ) + 1)) ^ 2 ≤ (1 / ((N : ℝ) + 1)) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (x n)]
  have hlim : Tendsto S atTop (𝓝 l2DiagInv) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [norm_sub_rev]
    exact hS_norm N
  exact isCompactOperator_of_tendsto hlim (Eventually.of_forall hS_comp)

theorem spectrum_mem_l2DiagInv_comp_adjoint (k : ℕ) :
    1 / ((k : ℝ) + 1) ^ 2 ∈ spectrum ℝ (l2DiagInv.comp l2DiagInv.adjoint) := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one (A := SeqL2 →L[ℝ] SeqL2)]
  intro hunit
  rcases hunit.exists_left_inv with ⟨B, hB⟩
  have h0 :
      ((1 / ((k : ℝ) + 1) ^ 2) • (1 : SeqL2 →L[ℝ] SeqL2) - l2DiagInv.comp l2DiagInv.adjoint)
        (lp.single 2 k (1 : ℝ)) = 0 := by
    have hadj : l2DiagInv.adjoint = l2DiagInv := isSelfAdjoint_l2DiagInv.adjoint_eq
    simp only [sub_apply, smul_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
      hadj, l2DiagInv_single, map_smul, smul_smul, mul_one]
    have heq : (1 / ((k : ℝ) + 1)) * (1 / ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) ^ 2 := by
      field_simp
    rw [heq, sub_self]
  have h1 := congrArg (fun T : SeqL2 →L[ℝ] SeqL2 ↦ T (lp.single 2 k (1 : ℝ))) hB
  simp only [mul_apply_eq_comp, h0, map_zero, one_apply_eq_self] at h1
  have hcoord := congrArg (fun z : SeqL2 ↦ z k) h1
  simp [Pi.single_eq_same] at hcoord

end L2DiagonalOperator

section NonlinearWitness

/-- The zeroth standard basis vector `e₀ = lp.single 2 0 1` in `SeqL2`. -/
noncomputable def e0 : SeqL2 := lp.single 2 0 (1 : ℝ)

private theorem e0_norm : ‖e0‖ = 1 := by
  simp [e0, lp.norm_single]

private theorem e0_ne_zero : e0 ≠ 0 := by
  intro h
  have := e0_norm
  rw [h, norm_zero] at this
  norm_num at this

private theorem l2DiagInv_e0 : l2DiagInv e0 = e0 := by
  simp [e0, l2DiagInv_single]

/-- Concrete nonlinear Tikhonov operator `F x = l2DiagInv x + (1 / 12) * ⟪e0, x⟫^3 • e0` on
`lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def nonlinTestOp (x : SeqL2) : SeqL2 :=
  l2DiagInv x + ((1 / 12 : ℝ) * ⟪e0, x⟫_ℝ ^ 3) • e0

/-- Fréchet derivative of `nonlinTestOp` at `x`:
`h ↦ l2DiagInv h + ((1 / 4) * ⟪e0, x⟫^2 * ⟪e0, h⟫) • e0`. -/
noncomputable def nonlinTestFDeriv (x : SeqL2) : SeqL2 →L[ℝ] SeqL2 :=
  l2DiagInv + (((1 / 4 : ℝ) * ⟪e0, x⟫_ℝ ^ 2) • (innerSL ℝ e0)).smulRight e0

@[simp]
theorem nonlinTestFDeriv_apply (x h : SeqL2) :
    nonlinTestFDeriv x h = l2DiagInv h + (((1 / 4 : ℝ) * ⟪e0, x⟫_ℝ ^ 2) * ⟪e0, h⟫_ℝ) • e0 := by
  simp [nonlinTestFDeriv, innerSL_apply_apply]

private theorem isSelfAdjoint_nonlinTestFDeriv (w : SeqL2) :
    IsSelfAdjoint (nonlinTestFDeriv w) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro a b
  simp only [ContinuousLinearMap.coe_coe, nonlinTestFDeriv_apply, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right]
  have hdiag_sym : ⟪l2DiagInv a, b⟫_ℝ = ⟪a, l2DiagInv b⟫_ℝ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 isSelfAdjoint_l2DiagInv) a b
  rw [hdiag_sym, real_inner_comm b e0, real_inner_comm a e0]
  ring

theorem hasFDerivAt_nonlinTestOp (x : SeqL2) :
    HasFDerivAt nonlinTestOp (nonlinTestFDeriv x) x := by
  have hlin : HasFDerivAt (fun z : SeqL2 ↦ ⟪e0, z⟫_ℝ) (innerSL ℝ e0) x :=
    (innerSL ℝ e0).hasFDerivAt
  have hpow : HasFDerivAt (fun z : SeqL2 ↦ ⟪e0, z⟫_ℝ ^ 3)
      (((3 : ℝ) * ⟪e0, x⟫_ℝ ^ 2) • innerSL ℝ e0) x := by
    convert hlin.pow 3 using 1
    refine ContinuousLinearMap.ext fun h ↦ ?_
    simp [innerSL_apply_apply]
  have hcub : HasFDerivAt (fun z : SeqL2 ↦ (1 / 12 : ℝ) * ⟪e0, z⟫_ℝ ^ 3)
      (((1 / 4 : ℝ) * ⟪e0, x⟫_ℝ ^ 2) • innerSL ℝ e0) x := by
    convert hpow.const_mul (1 / 12 : ℝ) using 1
    refine ContinuousLinearMap.ext fun h ↦ ?_
    simp [innerSL_apply_apply]
    ring
  have hsmul : HasFDerivAt (fun z : SeqL2 ↦ ((1 / 12 : ℝ) * ⟪e0, z⟫_ℝ ^ 3) • e0)
      ((((1 / 4 : ℝ) * ⟪e0, x⟫_ℝ ^ 2) • innerSL ℝ e0).smulRight e0) x :=
    hcub.smul_const e0
  exact l2DiagInv.hasFDerivAt.add hsmul

theorem isMinNormSolution_nonlinTestOp :
    IsMinNormSolution nonlinTestOp Set.univ (nonlinTestOp e0) 0 e0 := by
  rw [isMinNormSolution_iff]
  refine ⟨trivial, rfl, fun x _ hx ↦ ?_⟩
  have hy : nonlinTestOp e0 = (13 / 12 : ℝ) • e0 := by
    unfold nonlinTestOp
    rw [l2DiagInv_e0, real_inner_self_eq_norm_sq, e0_norm]
    module
  rw [hy] at hx
  have hx_tail : ∀ n : ℕ, n ≠ 0 → x n = 0 := by
    intro n hn
    have h1 := congrArg (fun z : SeqL2 ↦ z n) hx
    simp only [nonlinTestOp, lp.coeFn_add, Pi.add_apply, l2DiagInv_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, e0, lp.coeFn_single, Pi.single_eq_of_ne hn, mul_zero,
      add_zero] at h1
    have hpos : 1 / ((n : ℝ) + 1) ≠ 0 := by positivity
    exact (mul_eq_zero.1 h1).resolve_left hpos
  have hx_inner : ⟪e0, x⟫_ℝ = x 0 := by
    simp [e0, lp.inner_single_left]
  have hx0_eq : x 0 + (1 / 12 : ℝ) * (x 0) ^ 3 = 13 / 12 := by
    have h1 := congrArg (fun z : SeqL2 ↦ z 0) hx
    rw [nonlinTestOp, lp.coeFn_add, Pi.add_apply, l2DiagInv_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, hx_inner] at h1
    simp only [Nat.cast_zero, zero_add, div_one, one_mul, e0, lp.coeFn_single,
      Pi.single_eq_same, mul_one] at h1
    simpa using h1
  have hfac : (x 0 - 1) * ((x 0) ^ 2 + x 0 + 13) = 0 := by linarith
  have hquad_pos : 0 < (x 0) ^ 2 + x 0 + 13 := by nlinarith [sq_nonneg (x 0 + 1 / 2)]
  have hx0_one : x 0 = 1 := by
    rcases mul_eq_zero.1 hfac with h1 | h2
    · linarith
    · linarith
  have hx_eq_e0 : x = e0 := by
    ext n
    by_cases hn : n = 0
    · subst hn
      simp [e0, hx0_one]
    · simp [e0, hx_tail n hn, Pi.single_eq_of_ne hn]
  rw [hx_eq_e0]

theorem satisfiesLipschitzFDeriv_nonlinTestOp :
    SatisfiesLipschitzFDeriv nonlinTestOp nonlinTestFDeriv Set.univ e0 1 1 := by
  rw [satisfiesLipschitzFDeriv_iff]
  refine ⟨zero_lt_one, zero_le_one, Set.subset_univ _, fun x _ ↦ hasFDerivAt_nonlinTestOp x, ?_⟩
  intro x hx z hz
  have hx_norm : ‖x‖ ≤ 2 := by
    have hx_ball : ‖x - e0‖ < 1 := by simpa [dist_eq_norm] using hx
    calc ‖x‖ = ‖(x - e0) + e0‖ := by abel_nf
      _ ≤ ‖x - e0‖ + ‖e0‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by linarith [e0_norm]
      _ = 2 := by norm_num
  have hz_norm : ‖z‖ ≤ 2 := by
    have hz_ball : ‖z - e0‖ < 1 := by simpa [dist_eq_norm] using hz
    calc ‖z‖ = ‖(z - e0) + e0‖ := by abel_nf
      _ ≤ ‖z - e0‖ + ‖e0‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by linarith [e0_norm]
      _ = 2 := by norm_num
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  have hdiff : (nonlinTestFDeriv x - nonlinTestFDeriv z) h =
      ((1 / 4 : ℝ) * (⟪e0, x⟫_ℝ + ⟪e0, z⟫_ℝ) * ⟪e0, x - z⟫_ℝ * ⟪e0, h⟫_ℝ) • e0 := by
    simp only [sub_apply, nonlinTestFDeriv_apply, inner_sub_right]
    have halg :
        (1 / 4 : ℝ) * ⟪e0, x⟫_ℝ ^ 2 * ⟪e0, h⟫_ℝ - (1 / 4 : ℝ) * ⟪e0, z⟫_ℝ ^ 2 * ⟪e0, h⟫_ℝ =
          (1 / 4 : ℝ) * (⟪e0, x⟫_ℝ + ⟪e0, z⟫_ℝ) * (⟪e0, x⟫_ℝ - ⟪e0, z⟫_ℝ) * ⟪e0, h⟫_ℝ := by
      ring
    rw [add_sub_add_left_eq_sub, ← sub_smul, halg]
  have hsum_le : |⟪e0, x⟫_ℝ + ⟪e0, z⟫_ℝ| ≤ 4 := by
    have hx_le : |⟪e0, x⟫_ℝ| ≤ 2 := by
      calc |⟪e0, x⟫_ℝ| ≤ ‖e0‖ * ‖x‖ := abs_real_inner_le_norm e0 x
        _ = ‖x‖ := by rw [e0_norm, one_mul]
        _ ≤ 2 := hx_norm
    have hz_le : |⟪e0, z⟫_ℝ| ≤ 2 := by
      calc |⟪e0, z⟫_ℝ| ≤ ‖e0‖ * ‖z‖ := abs_real_inner_le_norm e0 z
        _ = ‖z‖ := by rw [e0_norm, one_mul]
        _ ≤ 2 := hz_norm
    calc |⟪e0, x⟫_ℝ + ⟪e0, z⟫_ℝ| ≤ |⟪e0, x⟫_ℝ| + |⟪e0, z⟫_ℝ| := abs_add_le _ _
      _ ≤ 2 + 2 := add_le_add hx_le hz_le
      _ = 4 := by norm_num
  have hxz_le : |⟪e0, x - z⟫_ℝ| ≤ ‖x - z‖ := by
    calc |⟪e0, x - z⟫_ℝ| ≤ ‖e0‖ * ‖x - z‖ := abs_real_inner_le_norm e0 (x - z)
      _ = ‖x - z‖ := by rw [e0_norm, one_mul]
  have hh_le : |⟪e0, h⟫_ℝ| ≤ ‖h‖ := by
    calc |⟪e0, h⟫_ℝ| ≤ ‖e0‖ * ‖h‖ := abs_real_inner_le_norm e0 h
      _ = ‖h‖ := by rw [e0_norm, one_mul]
  rw [hdiff, norm_smul, e0_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / 4)]
  calc (1 / 4 : ℝ) * |⟪e0, x⟫_ℝ + ⟪e0, z⟫_ℝ| * |⟪e0, x - z⟫_ℝ| * |⟪e0, h⟫_ℝ|
      ≤ (1 / 4 : ℝ) * 4 * ‖x - z‖ * ‖h‖ := by gcongr
    _ = 1 * ‖x - z‖ * ‖h‖ := by ring

theorem satisfiesRangeCondition_nonlinTestOp :
    SatisfiesRangeCondition nonlinTestOp nonlinTestFDeriv Set.univ e0 1 1 := by
  rw [satisfiesRangeCondition_iff]
  refine ⟨zero_lt_one, zero_le_one, Set.subset_univ _, fun x _ ↦ hasFDerivAt_nonlinTestOp x, ?_⟩
  intro x hx z hz
  have hx_norm : ‖x‖ ≤ 2 := by
    have hx_ball : ‖x - e0‖ < 1 := by simpa [dist_eq_norm] using hx
    calc ‖x‖ = ‖(x - e0) + e0‖ := by abel_nf
      _ ≤ ‖x - e0‖ + ‖e0‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by linarith [e0_norm]
      _ = 2 := by norm_num
  have hz_norm : ‖z‖ ≤ 2 := by
    have hz_ball : ‖z - e0‖ < 1 := by simpa [dist_eq_norm] using hz
    calc ‖z‖ = ‖(z - e0) + e0‖ := by abel_nf
      _ ≤ ‖z - e0‖ + ‖e0‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by linarith [e0_norm]
      _ = 2 := by norm_num
  let cz : ℝ := 1 + (1 / 4 : ℝ) * ⟪e0, z⟫_ℝ ^ 2
  have hcz_ge : 1 ≤ cz := by
    dsimp [cz]
    nlinarith [sq_nonneg ⟪e0, z⟫_ℝ]
  have hcz_ne : cz ≠ 0 := by linarith
  have hze0 : nonlinTestFDeriv z e0 = cz • e0 := by
    rw [nonlinTestFDeriv_apply, l2DiagInv_e0, real_inner_self_eq_norm_sq, e0_norm]
    dsimp [cz]
    module
  let coeff : ℝ := (1 / (4 * cz)) * (⟪e0, x⟫_ℝ ^ 2 - ⟪e0, z⟫_ℝ ^ 2)
  let R : SeqL2 →L[ℝ] SeqL2 :=
    ContinuousLinearMap.id ℝ SeqL2 + (coeff • innerSL ℝ e0).smulRight e0
  refine ⟨R, ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun h ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, R, add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      map_add, map_smul, hze0, nonlinTestFDeriv_apply, smul_smul]
    have hcancel : coeff * ⟪e0, h⟫_ℝ * cz =
        (1 / 4 : ℝ) * ⟪e0, x⟫_ℝ ^ 2 * ⟪e0, h⟫_ℝ - (1 / 4 : ℝ) * ⟪e0, z⟫_ℝ ^ 2 * ⟪e0, h⟫_ℝ := by
      dsimp [coeff]
      field_simp
    rw [hcancel]
    module
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
    have hid_sub : (ContinuousLinearMap.id ℝ SeqL2 - R) h =
        (-(coeff * ⟪e0, h⟫_ℝ)) • e0 := by
      simp only [R, sub_add_cancel_left, neg_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, innerSL_apply_apply, smul_eq_mul, neg_smul]
    have hsum_le : |⟪e0, x⟫_ℝ + ⟪e0, z⟫_ℝ| ≤ 4 := by
      have hx_le : |⟪e0, x⟫_ℝ| ≤ 2 := by
        calc |⟪e0, x⟫_ℝ| ≤ ‖e0‖ * ‖x‖ := abs_real_inner_le_norm e0 x
          _ = ‖x‖ := by rw [e0_norm, one_mul]
          _ ≤ 2 := hx_norm
      have hz_le : |⟪e0, z⟫_ℝ| ≤ 2 := by
        calc |⟪e0, z⟫_ℝ| ≤ ‖e0‖ * ‖z‖ := abs_real_inner_le_norm e0 z
          _ = ‖z‖ := by rw [e0_norm, one_mul]
          _ ≤ 2 := hz_norm
      calc |⟪e0, x⟫_ℝ + ⟪e0, z⟫_ℝ| ≤ |⟪e0, x⟫_ℝ| + |⟪e0, z⟫_ℝ| := abs_add_le _ _
        _ ≤ 2 + 2 := add_le_add hx_le hz_le
        _ = 4 := by norm_num
    have hxz_le : |⟪e0, x - z⟫_ℝ| ≤ ‖x - z‖ := by
      calc |⟪e0, x - z⟫_ℝ| ≤ ‖e0‖ * ‖x - z‖ := abs_real_inner_le_norm e0 (x - z)
        _ = ‖x - z‖ := by rw [e0_norm, one_mul]
    have hh_le : |⟪e0, h⟫_ℝ| ≤ ‖h‖ := by
      calc |⟪e0, h⟫_ℝ| ≤ ‖e0‖ * ‖h‖ := abs_real_inner_le_norm e0 h
        _ = ‖h‖ := by rw [e0_norm, one_mul]
    have hcoeff_le : |coeff| ≤ ‖x - z‖ := by
      have hfac_eq :
          coeff = (1 / (4 * cz)) * (⟪e0, x⟫_ℝ + ⟪e0, z⟫_ℝ) * ⟪e0, x - z⟫_ℝ := by
        dsimp [coeff]
        rw [inner_sub_right]
        ring
      rw [hfac_eq, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * cz))]
      have hdiv_le : 1 / (4 * cz) ≤ 1 / 4 := by
        gcongr
        linarith
      calc (1 / (4 * cz)) * |⟪e0, x⟫_ℝ + ⟪e0, z⟫_ℝ| * |⟪e0, x - z⟫_ℝ|
          ≤ (1 / 4) * 4 * ‖x - z‖ := by gcongr
        _ = ‖x - z‖ := by ring
    rw [hid_sub, norm_smul, e0_norm, mul_one, Real.norm_eq_abs, abs_neg, abs_mul]
    calc |coeff| * |⟪e0, h⟫_ℝ| ≤ ‖x - z‖ * ‖h‖ := by gcongr
      _ = 1 * ‖x - z‖ * ‖h‖ := by ring

theorem satisfiesImageCondition_nonlinTestFDeriv :
    SatisfiesImageCondition nonlinTestFDeriv e0 1 1 := by
  rw [satisfiesImageCondition_iff]
  refine ⟨zero_le_one, fun x hx z hz ↦ ?_⟩
  rcases (satisfiesRangeCondition_iff nonlinTestOp nonlinTestFDeriv Set.univ e0 1 1).1
    satisfiesRangeCondition_nonlinTestOp with ⟨_, _, _, _, hrc⟩
  rcases hrc x hx z hz with ⟨R, hR_eq, hR_norm⟩
  refine ⟨R.adjoint, ?_, ?_⟩
  · have hx_adj : (nonlinTestFDeriv x).adjoint = nonlinTestFDeriv x :=
      (isSelfAdjoint_nonlinTestFDeriv x).adjoint_eq
    have hz_adj : (nonlinTestFDeriv z).adjoint = nonlinTestFDeriv z :=
      (isSelfAdjoint_nonlinTestFDeriv z).adjoint_eq
    calc nonlinTestFDeriv x = (nonlinTestFDeriv x).adjoint := hx_adj.symm
      _ = ((nonlinTestFDeriv z).comp R).adjoint := by rw [hR_eq]
      _ = R.adjoint.comp (nonlinTestFDeriv z).adjoint := ContinuousLinearMap.adjoint_comp _ _
      _ = R.adjoint.comp (nonlinTestFDeriv z) := by rw [hz_adj]
  · calc ‖ContinuousLinearMap.id ℝ SeqL2 - R.adjoint‖
        = ‖(ContinuousLinearMap.id ℝ SeqL2 - R).adjoint‖ := by
          rw [map_sub, ContinuousLinearMap.adjoint_id]
      _ = ‖ContinuousLinearMap.id ℝ SeqL2 - R‖ := ContinuousLinearMap.adjoint.norm_map _
      _ ≤ 1 * ‖x - z‖ := hR_norm

/-- Joint non-vacuity witness on `lp (fun _ : ℕ ↦ ℝ) 2`: all hypotheses of Theorems 1, 2, and 4
hold simultaneously with `e0 ≠ 0`, and consequently no regularization parameter choice rule can
attain the `o(delta^(1/2))` rate `HasUniformRateLittleOSqrt`. -/
theorem joint_nonvacuity_witness :
    let H := SeqL2
    let xStar : H := 0
    let xDag : H := e0
    let y : H := nonlinTestOp xDag
    let u : H := (4 / 5 : ℝ) • e0
    xDag ≠ xStar ∧
    IsMinNormSolution nonlinTestOp Set.univ y xStar xDag ∧
    SatisfiesRangeCondition nonlinTestOp nonlinTestFDeriv Set.univ xDag 1 1 ∧
    SatisfiesImageCondition nonlinTestFDeriv xDag 1 1 ∧
    SatisfiesLipschitzFDeriv nonlinTestOp nonlinTestFDeriv Set.univ xDag 1 1 ∧
    IsCompactOperator (nonlinTestFDeriv xDag) ∧
    ¬ FiniteDimensional ℝ (LinearMap.range ((nonlinTestFDeriv xDag) : H →ₗ[ℝ] H)) ∧
    u ∈ (LinearMap.ker ((nonlinTestFDeriv xDag).adjoint : H →ₗ[ℝ] H))ᗮ ∧
    xDag - xStar = (nonlinTestFDeriv xDag).adjoint u ∧
    (1 : ℝ) * ‖u‖ < 1 := by
  dsimp only
  have hadj_e0 : (nonlinTestFDeriv e0).adjoint = nonlinTestFDeriv e0 :=
    (isSelfAdjoint_nonlinTestFDeriv e0).adjoint_eq
  have hcomp_deriv : IsCompactOperator (nonlinTestFDeriv e0) := by
    have hrank1_comp :
        IsCompactOperator
          (((1 : ℝ →L[ℝ] ℝ).smulRight e0).comp
            (((1 / 4 : ℝ) * ⟪e0, e0⟫_ℝ ^ 2) • innerSL ℝ e0)) :=
      (isCompactOperator_of_locallyCompactSpace_dom
        (((1 / 4 : ℝ) * ⟪e0, e0⟫_ℝ ^ 2) • innerSL ℝ e0)).clm_comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight e0)
    have hrank1_eq :
        ((1 : ℝ →L[ℝ] ℝ).smulRight e0).comp
            (((1 / 4 : ℝ) * ⟪e0, e0⟫_ℝ ^ 2) • innerSL ℝ e0) =
          (((1 / 4 : ℝ) * ⟪e0, e0⟫_ℝ ^ 2) • innerSL ℝ e0).smulRight e0 := by
      refine ContinuousLinearMap.ext fun h ↦ ?_
      simp [smul_smul]
    rw [hrank1_eq] at hrank1_comp
    exact isCompactOperator_l2DiagInv.add hrank1_comp
  have hinf_deriv :
      ¬ FiniteDimensional ℝ (LinearMap.range ((nonlinTestFDeriv e0) : SeqL2 →ₗ[ℝ] SeqL2)) := by
    intro hfin
    have hsub :
        LinearMap.range (l2DiagInv : SeqL2 →ₗ[ℝ] SeqL2) ≤
          LinearMap.range ((nonlinTestFDeriv e0) : SeqL2 →ₗ[ℝ] SeqL2) := by
      rintro _ ⟨z, rfl⟩
      refine ⟨z - ((1 / 5 : ℝ) * ⟪e0, z⟫_ℝ) • e0, ?_⟩
      simp only [ContinuousLinearMap.coe_coe, nonlinTestFDeriv_apply, map_sub, map_smul,
        l2DiagInv_e0, real_inner_self_eq_norm_sq, e0_norm]
      module
    exact not_finiteDimensional_range_l2DiagInv (Submodule.finiteDimensional_of_le hsub)
  have hu_src : e0 - 0 = (nonlinTestFDeriv e0).adjoint ((4 / 5 : ℝ) • e0) := by
    rw [hadj_e0, map_smul, nonlinTestFDeriv_apply, l2DiagInv_e0, real_inner_self_eq_norm_sq,
      e0_norm]
    module
  have hu_orth :
      (4 / 5 : ℝ) • e0 ∈ (LinearMap.ker ((nonlinTestFDeriv e0).adjoint : SeqL2 →ₗ[ℝ] SeqL2))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hw
    have hw_zero : (nonlinTestFDeriv e0).adjoint w = 0 := hw
    have hinner0 : ⟪(nonlinTestFDeriv e0).adjoint w, (4 / 5 : ℝ) • e0⟫_ℝ = 0 := by
      rw [hw_zero, inner_zero_left]
    rw [ContinuousLinearMap.adjoint_inner_left] at hinner0
    have hact : nonlinTestFDeriv e0 ((4 / 5 : ℝ) • e0) = e0 := by
      rw [map_smul, nonlinTestFDeriv_apply, l2DiagInv_e0, real_inner_self_eq_norm_sq, e0_norm]
      module
    rw [hact] at hinner0
    calc ⟪w, (4 / 5 : ℝ) • e0⟫_ℝ
        = (4 / 5 : ℝ) * ⟪w, e0⟫_ℝ := real_inner_smul_right w e0 (4 / 5)
      _ = (4 / 5 : ℝ) * 0 := by rw [hinner0]
      _ = 0 := mul_zero _
  have hu_bound : (1 : ℝ) * ‖(4 / 5 : ℝ) • e0‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), e0_norm]
    norm_num
  exact ⟨e0_ne_zero, isMinNormSolution_nonlinTestOp, satisfiesRangeCondition_nonlinTestOp,
    satisfiesImageCondition_nonlinTestFDeriv, satisfiesLipschitzFDeriv_nonlinTestOp,
    hcomp_deriv, hinf_deriv, hu_orth, hu_src, hu_bound⟩

end NonlinearWitness

section RegularizationWitness

private theorem nonlinTestOp_apply_zero (x : SeqL2) :
    nonlinTestOp x 0 = x 0 + (1 / 12 : ℝ) * (x 0) ^ 3 := by
  have hinner : ⟪e0, x⟫_ℝ = x 0 := by simp [e0, lp.inner_single_left]
  rw [nonlinTestOp, lp.coeFn_add, Pi.add_apply, l2DiagInv_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, hinner]
  simp [e0, Pi.single_eq_same]

private theorem nonlinTestOp_apply_ne_zero (x : SeqL2) {n : ℕ} (hn : n ≠ 0) :
    nonlinTestOp x n = (1 / ((n : ℝ) + 1)) * x n := by
  rw [nonlinTestOp, lp.coeFn_add, Pi.add_apply, l2DiagInv_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul]
  simp [e0, Pi.single_eq_of_ne hn]

private noncomputable def coord0Obj (y0 a t : ℝ) : ℝ :=
  (t + (1 / 12 : ℝ) * t ^ 3 - y0) ^ 2 + a * t ^ 2

private noncomputable def coord0Deriv (y0 a t : ℝ) : ℝ :=
  2 * (t + (1 / 12 : ℝ) * t ^ 3 - y0) * (1 + (1 / 4 : ℝ) * t ^ 2) + 2 * a * t

private theorem hasDerivAt_coord0Obj (y0 a t : ℝ) :
    HasDerivAt (coord0Obj y0 a) (coord0Deriv y0 a t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s + (1 / 12 : ℝ) * s ^ 3 - y0)
      (1 + (1 / 4 : ℝ) * t ^ 2) t := by
    have h3 : HasDerivAt (fun s : ℝ ↦ (1 / 12 : ℝ) * s ^ 3) ((1 / 4 : ℝ) * t ^ 2) t := by
      convert (hasDerivAt_pow 3 t).const_mul (1 / 12 : ℝ) using 1; ring
    simpa using ((hasDerivAt_id t).add h3).sub_const y0
  have hsq : HasDerivAt (fun s : ℝ ↦ (s + (1 / 12 : ℝ) * s ^ 3 - y0) ^ 2)
      (2 * (t + (1 / 12 : ℝ) * t ^ 3 - y0) * (1 + (1 / 4 : ℝ) * t ^ 2)) t := by
    convert h1.pow 2 using 1; ring
  have hpen : HasDerivAt (fun s : ℝ ↦ a * s ^ 2) (2 * a * t) t := by
    convert (hasDerivAt_pow 2 t).const_mul a using 1; ring
  exact hsq.add hpen

private theorem exists_isMin_coord0Obj (y0 : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ t0 : ℝ, ∀ t : ℝ, coord0Obj y0 a t0 ≤ coord0Obj y0 a t := by
  let R : ℝ := Real.sqrt (coord0Obj y0 a 0 / a) + 1
  have hR_nn : 0 ≤ R := by positivity
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, hR_nn⟩
  have hcont : Continuous (coord0Obj y0 a) := by unfold coord0Obj; fun_prop
  rcases isCompact_Icc.exists_isMinOn ⟨0, h0_mem⟩ hcont.continuousOn with ⟨t0, _, ht0_min⟩
  refine ⟨t0, fun t ↦ ?_⟩
  by_cases ht : t ∈ Set.Icc (-R) R
  · exact ht0_min ht
  · have hR_lt_abs : R < |t| := by
      by_contra hle; push Not at hle; exact ht (abs_le.1 hle)
    have h0_nn : 0 ≤ coord0Obj y0 a 0 / a := by unfold coord0Obj; positivity
    have hdiv_le : coord0Obj y0 a 0 / a ≤ R ^ 2 := by
      calc coord0Obj y0 a 0 / a = Real.sqrt (coord0Obj y0 a 0 / a) ^ 2 := (Real.sq_sqrt h0_nn).symm
        _ ≤ R ^ 2 := sq_le_sq' (by dsimp [R]; linarith [Real.sqrt_nonneg (coord0Obj y0 a 0 / a)])
            (by dsimp [R]; linarith)
    have hRsq_le : R ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs t]; exact sq_le_sq' (by linarith [abs_nonneg t]) hR_lt_abs.le
    have h1 : coord0Obj y0 a 0 ≤ R ^ 2 * a := (div_le_iff₀ ha).1 hdiv_le
    have h2 : a * R ^ 2 ≤ a * t ^ 2 := mul_le_mul_of_nonneg_left hRsq_le ha.le
    have h3 : a * t ^ 2 ≤ coord0Obj y0 a t := by
      unfold coord0Obj; linarith [sq_nonneg (t + (1 / 12 : ℝ) * t ^ 3 - y0)]
    exact (ht0_min h0_mem).trans (by linarith)

private noncomputable def coord0Min (y0 a : ℝ) : ℝ :=
  if h : 0 < a then Classical.choose (exists_isMin_coord0Obj y0 h) else 0

private theorem coord0Min_le (y0 : ℝ) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    coord0Obj y0 a (coord0Min y0 a) ≤ coord0Obj y0 a t := by
  simp only [coord0Min, ha, ↓reduceDIte]
  exact Classical.choose_spec (exists_isMin_coord0Obj y0 ha) t

private theorem coord0Deriv_coord0Min (y0 : ℝ) {a : ℝ} (ha : 0 < a) :
    coord0Deriv y0 a (coord0Min y0 a) = 0 :=
  IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall (coord0Min_le y0 ha))
    (hasDerivAt_coord0Obj y0 a _)

private theorem coord0Deriv_sub_le {y0 a t1 t2 : ℝ}
    (hy_lo : 5 / 6 ≤ y0) (hy_hi : y0 ≤ 4 / 3) (ha : 0 < a) (h12 : t1 ≤ t2) :
    t2 - t1 ≤ coord0Deriv y0 a t2 - coord0Deriv y0 a t1 := by
  set c : ℝ :=
    (1 / 48 : ℝ) * (t2 ^ 2) ^ 2 + (1 / 48 : ℝ) * (t1 ^ 2) ^ 2 +
    (1 / 48 : ℝ) * (t2 ^ 2 + t2 * t1) ^ 2 + (1 / 48 : ℝ) * (t1 ^ 2 + t2 * t1) ^ 2 +
    (1 / 2 : ℝ) * (t2 + t1 - y0 / 2) ^ 2 + (1 / 6 : ℝ) * (t2 - t1) ^ 2 +
    (1 - y0 ^ 2 / 8) + 2 * a
  have hdiff : coord0Deriv y0 a t2 - coord0Deriv y0 a t1 - (t2 - t1) = (t2 - t1) * c := by
    unfold coord0Deriv; dsimp [c]; ring
  have hc_nn : 0 ≤ c := by
    dsimp [c]
    have hy_sq : y0 ^ 2 ≤ 16 / 9 := by nlinarith
    nlinarith [sq_nonneg (t2 ^ 2), sq_nonneg (t1 ^ 2), sq_nonneg (t2 ^ 2 + t2 * t1),
      sq_nonneg (t1 ^ 2 + t2 * t1), sq_nonneg (t2 + t1 - y0 / 2), sq_nonneg (t2 - t1)]
  linarith [mul_nonneg (sub_nonneg.2 h12) hc_nn]

private theorem coord0Min_mem_Ioo {y0 a : ℝ}
    (hy_lo : 5 / 6 ≤ y0) (hy_hi : y0 ≤ 4 / 3) (ha : 0 < a) :
    0 < coord0Min y0 a ∧ coord0Min y0 a < 2 := by
  have hd0 := coord0Deriv_coord0Min y0 ha
  have hval0 : coord0Deriv y0 a 0 = -2 * y0 := by unfold coord0Deriv; ring
  have hval2 : coord0Deriv y0 a 2 = 4 * (8 / 3 - y0) + 4 * a := by unfold coord0Deriv; ring
  exact ⟨by by_contra hle; push Not at hle; linarith [coord0Deriv_sub_le hy_lo hy_hi ha hle],
    by by_contra hge; push Not at hge; linarith [coord0Deriv_sub_le hy_lo hy_hi ha hge]⟩

private theorem continuousOn_coord0Min {y0 : ℝ} (hy_lo : 5 / 6 ≤ y0) (hy_hi : y0 ≤ 4 / 3) :
    ContinuousOn (coord0Min y0) (Set.Ioi 0) := by
  rw [Metric.continuousOn_iff]
  intro a (ha : 0 < a) ε hε
  refine ⟨ε / 4, by positivity, fun b (hb : 0 < b) hba ↦ ?_⟩
  rw [Real.dist_eq] at hba ⊢
  have hda := coord0Deriv_coord0Min y0 ha
  have hdb := coord0Deriv_coord0Min y0 hb
  have htb := coord0Min_mem_Ioo hy_lo hy_hi hb
  have hdiff_d :
      coord0Deriv y0 a (coord0Min y0 b) - coord0Deriv y0 a (coord0Min y0 a) =
        2 * (a - b) * coord0Min y0 b := by
    rw [hda, sub_zero, ← sub_zero (coord0Deriv y0 a (coord0Min y0 b)), ← hdb]
    unfold coord0Deriv; ring
  have hle1 : |coord0Min y0 b - coord0Min y0 a| ≤
      |coord0Deriv y0 a (coord0Min y0 b) - coord0Deriv y0 a (coord0Min y0 a)| := by
    rcases le_total (coord0Min y0 b) (coord0Min y0 a) with h | h
    · have h1 := coord0Deriv_sub_le hy_lo hy_hi ha h
      rw [abs_sub_comm (coord0Min y0 b), abs_sub_comm (coord0Deriv y0 a _),
        abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (by linarith)]
      exact h1
    · have h1 := coord0Deriv_sub_le hy_lo hy_hi ha h
      rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (by linarith)]
      exact h1
  rw [hdiff_d, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos htb.1,
    abs_sub_comm a b] at hle1
  nlinarith

private noncomputable def regTestCoord (a : ℝ) (yDelta : SeqL2) (n : ℕ) : ℝ :=
  if n = 0 then coord0Min (yDelta 0) a
  else ((1 / ((n : ℝ) + 1)) / ((1 / ((n : ℝ) + 1)) ^ 2 + a)) * yDelta n

private theorem regTestCoord_memℓp {a : ℝ} (ha : 0 < a) (yDelta : SeqL2) :
    Memℓp (regTestCoord a yDelta) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hsum0 : Summable (fun n : ℕ ↦ if n = 0 then (coord0Min (yDelta 0) a) ^ 2 else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp [Finset.mem_singleton.not.1 hn]
  refine (((seqL2_summable_sq yDelta).mul_left ((1 / a) ^ 2)).add hsum0).of_nonneg_of_le
    (fun _ ↦ sq_nonneg _) fun n ↦ ?_
  dsimp only [regTestCoord]
  split_ifs with hn
  · linarith [show 0 ≤ (1 / a) ^ 2 * (yDelta n) ^ 2 by positivity]
  · set c : ℝ := 1 / ((n : ℝ) + 1)
    have hc_le : c ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hfrac_le : c / (c ^ 2 + a) ≤ 1 / a := by
      rw [div_le_div_iff₀ (by positivity) ha]; nlinarith [show 0 < c by positivity]
    have hsq : (c / (c ^ 2 + a)) ^ 2 ≤ (1 / a) ^ 2 := by
      nlinarith [show 0 ≤ c / (c ^ 2 + a) by positivity]
    have hmul : ((c / (c ^ 2 + a)) * yDelta n) ^ 2 ≤ (1 / a) ^ 2 * (yDelta n) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    linarith

private noncomputable def regTestOp (a : ℝ) (yDelta : SeqL2) : SeqL2 :=
  if h : 0 < a then ⟨regTestCoord a yDelta, regTestCoord_memℓp h yDelta⟩ else 0

private theorem isTikhonovMinimizer_regTestOp {a : ℝ} (ha : 0 < a) (yDelta : SeqL2) :
    IsTikhonovMinimizer nonlinTestOp Set.univ 0 yDelta a (regTestOp a yDelta) := by
  rw [isTikhonovMinimizer_iff]
  refine ⟨trivial, fun x _ ↦ ?_⟩
  simp only [tikhonovFunctional_apply, sub_zero, seqL2_norm_sq]
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← (seqL2_summable_sq _).tsum_add ((seqL2_summable_sq _).mul_left a),
    ← (seqL2_summable_sq _).tsum_add ((seqL2_summable_sq _).mul_left a)]
  refine ((seqL2_summable_sq _).add ((seqL2_summable_sq _).mul_left a)).tsum_mono
    ((seqL2_summable_sq _).add ((seqL2_summable_sq _).mul_left a)) fun n ↦ ?_
  dsimp only
  have hreg_n : regTestOp a yDelta n = regTestCoord a yDelta n := by simp [regTestOp, ha]
  by_cases hn : n = 0
  · subst hn
    simp only [lp.coeFn_sub, Pi.sub_apply, nonlinTestOp_apply_zero, hreg_n, regTestCoord,
      ↓reduceIte]
    exact coord0Min_le (yDelta 0) ha (x 0)
  · simp only [lp.coeFn_sub, Pi.sub_apply, nonlinTestOp_apply_ne_zero _ hn, hreg_n,
      regTestCoord, hn, ↓reduceIte]
    set c : ℝ := 1 / ((n : ℝ) + 1); set d : ℝ := yDelta n; set t : ℝ := x n
    have hden : c ^ 2 + a ≠ 0 := by positivity
    have hid :
        (c * t - d) ^ 2 + a * t ^ 2 -
          ((c * (c / (c ^ 2 + a) * d) - d) ^ 2 + a * (c / (c ^ 2 + a) * d) ^ 2) =
          (c ^ 2 + a) * (t - c / (c ^ 2 + a) * d) ^ 2 := by
      field_simp; ring
    linarith [show 0 ≤ (c ^ 2 + a) * (t - c / (c ^ 2 + a) * d) ^ 2 by positivity]

private theorem continuousOn_residual_regTestOp {yDelta : SeqL2}
    (hy_lo : 5 / 6 ≤ yDelta 0) (hy_hi : yDelta 0 ≤ 4 / 3) :
    ContinuousOn (fun a : ℝ ↦ ‖nonlinTestOp (regTestOp a yDelta) - yDelta‖) (Set.Ioi 0) := by
  let g : ℕ → ℝ → ℝ := fun n a ↦
    if n = 0 then
      (coord0Min (yDelta 0) a + (1 / 12 : ℝ) * (coord0Min (yDelta 0) a) ^ 3 - yDelta 0) ^ 2
    else
      (a / ((1 / ((n : ℝ) + 1)) ^ 2 + a)) ^ 2 * (yDelta n) ^ 2
  have htsum_eq : ∀ a ∈ Set.Ioi (0 : ℝ),
      ‖nonlinTestOp (regTestOp a yDelta) - yDelta‖ ^ 2 = ∑' n : ℕ, g n a := by
    intro a (ha : 0 < a)
    rw [seqL2_norm_sq]
    refine tsum_congr fun n ↦ ?_
    have hreg_n : regTestOp a yDelta n = regTestCoord a yDelta n := by simp [regTestOp, ha]
    by_cases hn : n = 0
    · subst hn; simp [g, nonlinTestOp_apply_zero, hreg_n, regTestCoord]
    · simp only [g, hn, ↓reduceIte, lp.coeFn_sub, Pi.sub_apply,
        nonlinTestOp_apply_ne_zero _ hn, hreg_n, regTestCoord]
      set c : ℝ := 1 / ((n : ℝ) + 1)
      have hden : c ^ 2 + a ≠ 0 := by positivity
      field_simp; ring
  have hcont_g : ∀ n : ℕ, ContinuousOn (g n) (Set.Ioi 0) := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; have hc0 := continuousOn_coord0Min hy_lo hy_hi; simp only [g, ↓reduceIte]
      exact ((hc0.add (continuousOn_const.mul (hc0.pow 3))).sub continuousOn_const).pow 2
    · simp only [g, hn, ↓reduceIte]
      refine ContinuousOn.mul (ContinuousOn.pow ?_ 2) continuousOn_const
      exact continuousOn_id.div (continuousOn_const.add continuousOn_id)
        fun a (ha : 0 < a) ↦ by positivity
  let u : ℕ → ℝ := fun n ↦ (if n = 0 then (16 : ℝ) else 0) + (yDelta n) ^ 2
  have hu : Summable u :=
    (summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp [Finset.mem_singleton.not.1 hn]).add (seqL2_summable_sq yDelta)
  have hbound : ∀ n : ℕ, ∀ a ∈ Set.Ioi (0 : ℝ), ‖g n a‖ ≤ u n := fun n a (ha : 0 < a) ↦ by
    by_cases hn : n = 0
    · subst hn
      rcases coord0Min_mem_Ioo hy_lo hy_hi ha with ⟨ht0, ht2⟩
      simp only [g, u, ↓reduceIte, Real.norm_eq_abs]; rw [abs_of_nonneg (sq_nonneg _)]
      have ht3_nn : (0 : ℝ) ≤ (coord0Min (yDelta 0) a) ^ 3 := by positivity
      have ht3_le : (coord0Min (yDelta 0) a) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ ht0.le ht2.le 3
      have hlo : -4 ≤ coord0Min (yDelta 0) a + (1 / 12 : ℝ) * (coord0Min (yDelta 0) a) ^ 3 -
          yDelta 0 := by linarith
      have hhi : coord0Min (yDelta 0) a + (1 / 12 : ℝ) * (coord0Min (yDelta 0) a) ^ 3 -
          yDelta 0 ≤ 4 := by linarith
      nlinarith [sq_nonneg (yDelta 0)]
    · simp only [g, u, hn, ↓reduceIte, zero_add, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity)]
      set c : ℝ := 1 / ((n : ℝ) + 1)
      have hfrac_le : a / (c ^ 2 + a) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [sq_nonneg c]
      have hsq : (a / (c ^ 2 + a)) ^ 2 ≤ 1 := by nlinarith [show 0 ≤ a / (c ^ 2 + a) by positivity]
      nlinarith [sq_nonneg (yDelta n)]
  refine (Real.continuous_sqrt.comp_continuousOn
    (continuousOn_tsum hcont_g hu hbound)).congr fun a ha ↦ ?_
  simp only [Function.comp_apply, ← htsum_eq a ha, Real.sqrt_sq (norm_nonneg _)]

private theorem exists_dp_regTestOp {delta : ℝ} {yDelta : SeqL2}
    (hd_pos : 0 < delta) (hd_lt : delta < 1 / 4) (hyDelta : ‖yDelta - nonlinTestOp e0‖ ≤ delta) :
    ∃ a : ℝ, SatisfiesDiscrepancyPrinciple nonlinTestOp regTestOp 2 delta yDelta a := by
  have hy0 : nonlinTestOp e0 0 = 13 / 12 := by
    rw [nonlinTestOp_apply_zero]; simp [e0, Pi.single_eq_same]; norm_num
  have hyDelta0_diff : |yDelta 0 - 13 / 12| ≤ delta := by
    have hcoord := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0)
      (yDelta - nonlinTestOp e0) 0
    simpa [lp.coeFn_sub, Pi.sub_apply, hy0, Real.norm_eq_abs] using hcoord.trans hyDelta
  have hy_lo : 5 / 6 ≤ yDelta 0 := by linarith [(abs_le.1 hyDelta0_diff).1]
  have hy_hi : yDelta 0 ≤ 4 / 3 := by linarith [(abs_le.1 hyDelta0_diff).2]
  have hev_le := eventually_residual_le_of_isTikhonovMinimizer regTestOp trivial rfl hd_pos.le
    hyDelta (show 0 < delta / 2 by positivity)
    (by filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
        exact isTikhonovMinimizer_regTestOp ha yDelta)
  have hev_lo : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      0 < a ∧ a ≤ 100 ∧ ‖nonlinTestOp (regTestOp a yDelta) - yDelta‖ ≤ 2 * delta := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 100)), hev_le] with
      a (ha : 0 < a) hlt hle
    exact ⟨ha, hlt.le, by linarith⟩
  rcases hev_lo.exists with ⟨a_lo, ha_lo_pos, ha_lo_le, hres_lo⟩
  have hres_hi : 2 * delta ≤ ‖nonlinTestOp (regTestOp 100 yDelta) - yDelta‖ := by
    set t : ℝ := coord0Min (yDelta 0) 100
    have ha100 : (0 : ℝ) < 100 := by norm_num
    rcases coord0Min_mem_Ioo hy_lo hy_hi ha100 with ⟨ht0, ht2⟩
    have ht_deriv := coord0Deriv_coord0Min (yDelta 0) ha100
    have ht_le : t ≤ 1 / 30 := by
      unfold coord0Deriv at ht_deriv
      have hpos1 : 0 ≤ (t + (1 / 12 : ℝ) * t ^ 3) * (1 + (1 / 4 : ℝ) * t ^ 2) := by positivity
      have hfac : 1 + (1 / 4 : ℝ) * t ^ 2 ≤ 2 := by nlinarith
      have hy_fac : yDelta 0 * (1 + (1 / 4 : ℝ) * t ^ 2) ≤ (4 / 3 : ℝ) * 2 := by nlinarith
      nlinarith
    have hcubic_le : t + (1 / 12 : ℝ) * t ^ 3 ≤ 1 / 20 := by
      linarith [pow_le_pow_left₀ ht0.le ht_le 3]
    have hcoord_eq :
        (nonlinTestOp (regTestOp 100 yDelta) - yDelta) 0 = t + (1 / 12 : ℝ) * t ^ 3 - yDelta 0 := by
      simp [nonlinTestOp_apply_zero, regTestOp, ha100, regTestCoord, t]
    have hcoord_le := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0)
      (nonlinTestOp (regTestOp 100 yDelta) - yDelta) 0
    rw [hcoord_eq, Real.norm_eq_abs] at hcoord_le
    exact le_trans (by rw [abs_of_nonpos (by linarith)]; linarith) hcoord_le
  have hcont_Icc : ContinuousOn (fun a : ℝ ↦ ‖nonlinTestOp (regTestOp a yDelta) - yDelta‖)
      (Set.Icc a_lo 100) :=
    (continuousOn_residual_regTestOp hy_lo hy_hi).mono fun a ha ↦ lt_of_lt_of_le ha_lo_pos ha.1
  rcases intermediate_value_Icc ha_lo_le hcont_Icc ⟨hres_lo, hres_hi⟩ with ⟨a, ha_Icc, ha_eq⟩
  exact ⟨a, (satisfiesDiscrepancyPrinciple_iff _ _ _ _ _ _).2
    ⟨lt_of_lt_of_le ha_lo_pos ha_Icc.1, ha_eq⟩⟩

/-- Joint regularization non-vacuity witness on `lp (fun _ : ℕ ↦ ℝ) 2`: for `nonlinTestOp`
with `xStar = 0`, `xDag = e0`, and `y = nonlinTestOp e0`, there exist a global Tikhonov
minimizer map `xReg : ℝ → SeqL2 → SeqL2`, a Morozov discrepancy principle parameter choice rule
`alphaDP` (Rule 1 with `tau = 2`), and a sequential discrepancy principle parameter choice rule
`alphaSDP` (Rule 2 with `tau = 2`, `alpha0 = 1`, `gamma = 1 / 2`) such that neither rule
achieves `HasUniformRateLittleOSqrt`. -/
theorem joint_nonvacuity_regularization_witness :
    let H := SeqL2
    let xStar : H := 0
    let xDag : H := e0
    let y : H := nonlinTestOp xDag
    ∃ (xReg : ℝ → H → H) (alphaDP alphaSDP : ℝ → H → ℝ),
      (∀ a > 0, ∀ yDelta : H,
        IsTikhonovMinimizer nonlinTestOp Set.univ xStar yDelta a (xReg a yDelta)) ∧
      (∀ᶠ delta in 𝓝[>] (0 : ℝ), ∀ yDelta : H, ‖yDelta - y‖ ≤ delta →
        SatisfiesDiscrepancyPrinciple nonlinTestOp xReg 2 delta yDelta
          (alphaDP delta yDelta)) ∧
      (∀ delta > 0, ∀ yDelta : H, ‖yDelta - y‖ ≤ delta →
        SatisfiesSequentialDiscrepancyPrinciple nonlinTestOp xReg 2 1 (1 / 2) delta yDelta
          (alphaSDP delta yDelta)) ∧
      ¬ HasUniformRateLittleOSqrt xReg alphaDP y xDag ∧
      ¬ HasUniformRateLittleOSqrt xReg alphaSDP y xDag := by
  classical
  dsimp only
  let y : SeqL2 := nonlinTestOp e0
  let alphaDP : ℝ → SeqL2 → ℝ := fun delta yDelta ↦
    if h : 0 < delta ∧ delta < 1 / 4 ∧ ‖yDelta - y‖ ≤ delta then
      Classical.choose (exists_dp_regTestOp h.1 h.2.1 h.2.2)
    else 1
  have hex_sdp : ∀ delta : ℝ, 0 < delta → ∀ yDelta : SeqL2, ‖yDelta - y‖ ≤ delta →
      ∃ a : ℝ, SatisfiesSequentialDiscrepancyPrinciple nonlinTestOp regTestOp 2 1 (1 / 2)
        delta yDelta a := fun delta hd yDelta hyDelta ↦
    exists_sequentialDiscrepancyPrinciple regTestOp trivial rfl hd hyDelta
      (by norm_num) zero_lt_one (by norm_num) (by norm_num)
      (by filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
          exact isTikhonovMinimizer_regTestOp ha yDelta)
  let alphaSDP : ℝ → SeqL2 → ℝ := fun delta yDelta ↦
    if h : 0 < delta ∧ ‖yDelta - y‖ ≤ delta then
      Classical.choose (hex_sdp delta h.1 yDelta h.2)
    else 1
  have hmin_all : ∀ a > 0, ∀ yDelta : SeqL2,
      IsTikhonovMinimizer nonlinTestOp Set.univ 0 yDelta a (regTestOp a yDelta) :=
    fun _ ha yDelta ↦ isTikhonovMinimizer_regTestOp ha yDelta
  have hdp_ev : ∀ᶠ delta in 𝓝[>] (0 : ℝ), ∀ yDelta : SeqL2, ‖yDelta - y‖ ≤ delta →
      SatisfiesDiscrepancyPrinciple nonlinTestOp regTestOp 2 delta yDelta
        (alphaDP delta yDelta) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with
      delta (hd_pos : 0 < delta) (hd_lt : delta < 1 / 4) yDelta hyDelta
    dsimp only [alphaDP]; split_ifs with h
    · exact Classical.choose_spec (exists_dp_regTestOp h.1 h.2.1 h.2.2)
    · exact absurd ⟨hd_pos, hd_lt, hyDelta⟩ h
  have hsdp_all : ∀ delta > 0, ∀ yDelta : SeqL2, ‖yDelta - y‖ ≤ delta →
      SatisfiesSequentialDiscrepancyPrinciple nonlinTestOp regTestOp 2 1 (1 / 2) delta yDelta
        (alphaSDP delta yDelta) := by
    intro delta hd_pos yDelta hyDelta
    dsimp only [alphaSDP]; split_ifs with h
    · exact Classical.choose_spec (hex_sdp delta h.1 yDelta h.2)
    · exact absurd ⟨hd_pos, hyDelta⟩ h
  rcases joint_nonvacuity_witness with ⟨hne, hmin_norm, hrc, _, hlip, hcomp, hinf, _, hsrc, hLu⟩
  have hno_dp : ¬ HasUniformRateLittleOSqrt regTestOp alphaDP y e0 := fun hrate ↦ by
    have hdp_pair : ∀ᶠ delta in 𝓝[>] (0 : ℝ), ∀ yDelta : SeqL2, ‖yDelta - y‖ ≤ delta →
        IsTikhonovMinimizer nonlinTestOp Set.univ 0 yDelta (alphaDP delta yDelta)
          (regTestOp (alphaDP delta yDelta) yDelta) ∧
        SatisfiesDiscrepancyPrinciple nonlinTestOp regTestOp 2 delta yDelta
          (alphaDP delta yDelta) := by
      filter_upwards [hdp_ev] with delta hd yDelta hyDelta
      have hdp_d := hd yDelta hyDelta
      exact ⟨hmin_all _ ((satisfiesDiscrepancyPrinciple_iff _ _ _ _ _ _).1 hdp_d).1 yDelta, hdp_d⟩
    exact hne (saturation_compact_infiniteRank regTestOp alphaDP hmin_norm hrc hcomp hinf
      (by norm_num) hdp_pair hrate)
  have hno_sdp : ¬ HasUniformRateLittleOSqrt regTestOp alphaSDP y e0 := fun hrate ↦ by
    rcases exists_pos_mem_spectrum_tendsto_zero_of_isCompactOperator hcomp hinf with
      ⟨lam, hlam_pos, hlam_mem, hlam_lim⟩
    have hsdp_pair : ∀ᶠ delta in 𝓝[>] (0 : ℝ), ∀ yDelta : SeqL2, ‖yDelta - y‖ ≤ delta →
        IsTikhonovMinimizer nonlinTestOp Set.univ 0 yDelta (alphaSDP delta yDelta)
          (regTestOp (alphaSDP delta yDelta) yDelta) ∧
        SatisfiesSequentialDiscrepancyPrinciple nonlinTestOp regTestOp 2 1 (1 / 2) delta yDelta
          (alphaSDP delta yDelta) := by
      filter_upwards [self_mem_nhdsWithin] with delta (hd_pos : 0 < delta) yDelta hyDelta
      have hsdp_d := hsdp_all delta hd_pos yDelta hyDelta
      have ha_pos := sequentialGrid_pos zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
        ((satisfiesSequentialDiscrepancyPrinciple_iff _ _ _ _ _ _ _ _).1 hsdp_d).1
      exact ⟨hmin_all _ ha_pos yDelta, hsdp_d⟩
    exact hne (saturation_of_lipschitzFDeriv regTestOp alphaSDP hmin_norm hlip hlam_pos
      hlam_mem hlam_lim (by norm_num) hsrc hLu
      (Or.inr ⟨1, 1 / 2, zero_lt_one, by norm_num, by norm_num, hsdp_pair⟩) hrate)
  exact ⟨regTestOp, alphaDP, alphaSDP, hmin_all, hdp_ev, hsdp_all, hno_dp, hno_sdp⟩

end RegularizationWitness

end Papers.arxiv_2405_08269
