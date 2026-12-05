/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Bracci, Eva A. Gallardo-Gutiérrez,
   "Invariant subspaces for finite index shifts in Hardy spaces", arXiv:2411.01933,
   https://arxiv.org/abs/2411.01933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01933.Preliminaries

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Intertwining
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

/-!
# Finite-Defect Contractions, Backward-Shift Universality, and the Invariant Subspace Problem

Defect subspaces, defect indices $\delta(T) = \dim \overline{(I - T^* T)H}$, universality of the
finite-index backward shift for $C_{0\cdot}$ contractions of finite defect, and the complete
reduction of the invariant subspace problem for contractions of finite defect to the non-existence
of maximal closed shift-invariant subspaces of codimension at least $2$ (Bracci and
Gallardo-Gutiérrez, *Invariant subspaces for finite index shifts in Hardy spaces*,
`arXiv:2411.01933`, Introduction).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_01933.defectSubspace`: the defect subspace $\overline{(I - T^* T)H}$.
- `Papers.arxiv_2411_01933.defectIndex`: the defect index
  $\delta(T) = \dim \overline{(I - T^* T)H}$.
- `Papers.arxiv_2411_01933.finiteDimensional_defectSubspace_of_defectIndex_lt_aleph0`:
  finite-dimensionality of `defectSubspace T` from $\delta(T) < \aleph_0$.
- `Papers.arxiv_2411_01933.exists_isometry_intertwine_backwardShift`: isometric embedding of a
  $C_{0\cdot}$ contraction with $\delta(T) \le d$ intertwining $T$ with $S^*$.
- `Papers.arxiv_2411_01933.exists_nontrivial_invariant_subspace_of_no_maximal`: every contraction
  with finite defect on a complex Hilbert space of dimension $\ge 2$ admits a nontrivial closed
  invariant subspace, given the no-maximal-subspace theorem for finite-index shifts.
-/

public section
noncomputable section

namespace Papers.arxiv_2411_01933

open Complex Filter MeasureTheory Metric Set Submodule TauCeti Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Defect subspace and defect index -/

section Defect

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The defect subspace $\overline{(I - T^* T)H}$ of a bounded linear operator $T$ on a complex
Hilbert space $H$. -/
def defectSubspace (T : H →L[ℂ] H) : Submodule ℂ H :=
  ((1 - ContinuousLinearMap.adjoint T ∘L T).range).topologicalClosure

/-- Explicit formula for `defectSubspace`. -/
theorem defectSubspace_def (T : H →L[ℂ] H) :
    defectSubspace T = ((1 - ContinuousLinearMap.adjoint T ∘L T).range).topologicalClosure := by
  rfl

/-- The defect index $\delta(T) = \dim \overline{(I - T^* T)H}$ of a bounded linear operator $T$.
-/
def defectIndex (T : H →L[ℂ] H) : Cardinal :=
  Module.rank ℂ ↥(defectSubspace T)

/-- Explicit formula for `defectIndex`. -/
theorem defectIndex_def (T : H →L[ℂ] H) :
    defectIndex T = Module.rank ℂ ↥(defectSubspace T) := by
  rfl

/-- Finite defect index $\delta(T) < \aleph_0$ implies `defectSubspace T` is finite-dimensional. -/
theorem finiteDimensional_defectSubspace_of_defectIndex_lt_aleph0 {T : H →L[ℂ] H}
    (hdef : defectIndex T < Cardinal.aleph0) :
    FiniteDimensional ℂ ↥(defectSubspace T) := by
  rw [defectIndex_def] at hdef
  let b := Module.Basis.ofVectorSpace ℂ ↥(defectSubspace T)
  have hmk : Cardinal.mk (Module.Basis.ofVectorSpaceIndex ℂ ↥(defectSubspace T)) <
      Cardinal.aleph0 := by
    rwa [b.mk_eq_rank'']
  have : Finite (Module.Basis.ofVectorSpaceIndex ℂ ↥(defectSubspace T)) :=
    Cardinal.lt_aleph0_iff_finite.mp hmk
  exact Module.Finite.of_basis b

/-- Adjoint of the identity operator is the identity operator. -/
private lemma adjoint_one_eq : ContinuousLinearMap.adjoint (1 : H →L[ℂ] H) = 1 := by
  rw [← ContinuousLinearMap.star_eq_adjoint, star_one]

/-- A self-adjoint continuous linear operator is symmetric. -/
private lemma isSymmetric_of_isSelfAdjoint {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    (A : H →ₗ[ℂ] H).IsSymmetric := by
  have hadj : ContinuousLinearMap.adjoint A = A := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact hA.star_eq
  intro x y
  change ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right, hadj]

/-- For any self-adjoint operator $A$, $\overline{\mathrm{ran}(A)} = (\ker A)^\perp$. -/
private lemma topologicalClosure_range_eq_ker_orthogonal_of_adjoint_eq {A : H →L[ℂ] H}
    (hA : ContinuousLinearMap.adjoint A = A) :
    A.range.topologicalClosure = A.kerᗮ := by
  have : CompleteSpace A.range.topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hcl_orth : A.range.topologicalClosureᗮ = A.rangeᗮ := by
    ext y
    constructor
    · intro hy
      rw [Submodule.mem_orthogonal] at hy ⊢
      exact fun x hx ↦ hy x (Submodule.le_topologicalClosure _ hx)
    · intro hy
      rw [Submodule.mem_orthogonal] at hy ⊢
      intro z hz
      have hclosed : IsClosed {w : H | ⟪w, y⟫_ℂ = 0} :=
        isClosed_eq (Continuous.inner continuous_id continuous_const) continuous_const
      exact hclosed.closure_subset_iff.mpr (fun w hw ↦ hy w hw) hz
  have horth : A.range.topologicalClosureᗮ = A.ker := by
    rw [hcl_orth]
    ext y
    simp only [Submodule.mem_orthogonal, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      LinearMap.mem_ker]
    constructor
    · intro hy
      refine ext_inner_left ℂ fun x ↦ ?_
      rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left, hA]
      exact hy (A x) ⟨x, rfl⟩
    · rintro hy _ ⟨x, rfl⟩
      rw [← ContinuousLinearMap.adjoint_inner_right, hA, hy, inner_zero_right]
  rw [← horth, Submodule.orthogonal_orthogonal]

private lemma adjoint_cfc_sqrt {A : H →L[ℂ] H} :
    ContinuousLinearMap.adjoint (CFC.sqrt A) = CFC.sqrt A := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  exact (CFC.sqrt_nonneg A).isSelfAdjoint.star_eq

private lemma cfc_sqrt_comp_self {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    CFC.sqrt A ∘L CFC.sqrt A = A :=
  CFC.sqrt_mul_sqrt_self A hA

private lemma norm_cfc_sqrt_apply_sq {A : H →L[ℂ] H} (hA : 0 ≤ A) (x : H) :
    ‖CFC.sqrt A x‖ ^ 2 = RCLike.re ⟪A x, x⟫_ℂ := by
  have h1 : ⟪CFC.sqrt A x, CFC.sqrt A x⟫_ℂ = ⟪A x, x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_cfc_sqrt]
    have hcomp : CFC.sqrt A (CFC.sqrt A x) = A x :=
      congrArg (fun S : H →L[ℂ] H ↦ S x) (cfc_sqrt_comp_self hA)
    rw [hcomp]
  have h2 : (‖CFC.sqrt A x‖ ^ 2 : ℝ) = RCLike.re ⟪CFC.sqrt A x, CFC.sqrt A x⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
  rw [h2, h1]

private lemma ker_cfc_sqrt {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    (CFC.sqrt A).ker = A.ker := by
  ext x
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro hx
    have hcomp : CFC.sqrt A (CFC.sqrt A x) = A x :=
      congrArg (fun S : H →L[ℂ] H ↦ S x) (cfc_sqrt_comp_self hA)
    rw [← hcomp, hx, map_zero]
  · intro hx
    have hsq := norm_cfc_sqrt_apply_sq hA x
    rw [hx, inner_zero_left, map_zero] at hsq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private lemma topologicalClosure_range_cfc_sqrt {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    (CFC.sqrt A).range.topologicalClosure = A.kerᗮ := by
  rw [topologicalClosure_range_eq_ker_orthogonal_of_adjoint_eq adjoint_cfc_sqrt,
    ker_cfc_sqrt hA]

/-- For a contraction $T$ ($\|T\| \le 1$), $I - T^* T \ge 0$. -/
private lemma one_sub_adjoint_comp_nonneg {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    0 ≤ 1 - ContinuousLinearMap.adjoint T ∘L T := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨isSymmetric_of_isSelfAdjoint ?_, fun x ↦ ?_⟩
  · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, map_sub, adjoint_one_eq,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, one_apply_eq_self,
      ContinuousLinearMap.comp_apply, inner_sub_left, map_sub,
      ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_pow,
      RCLike.ofReal_re, RCLike.ofReal_re, sub_nonneg]
    have hle : ‖T x‖ ≤ ‖x‖ :=
      (ContinuousLinearMap.le_opNorm T x).trans
        (by simpa using mul_le_mul_of_nonneg_right hT (norm_nonneg x))
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- For a contraction $T$ and defect operator $D = \sqrt{I - T^* T}$, $\|D x\|^2 = \|x\|^2 -
\|T x\|^2$. -/
private lemma norm_defect_apply_sq {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) (x : H) :
    ‖CFC.sqrt (1 - ContinuousLinearMap.adjoint T ∘L T) x‖ ^ 2 = ‖x‖ ^ 2 - ‖T x‖ ^ 2 := by
  rw [norm_cfc_sqrt_apply_sq (one_sub_adjoint_comp_nonneg hT) x,
    sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, inner_sub_left, map_sub,
    ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

/-- For a contraction $T$, the range of $\sqrt{I - T^* T}$ lies inside `defectSubspace T`. -/
private lemma defect_apply_mem_defectSubspace {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) (x : H) :
    CFC.sqrt (1 - ContinuousLinearMap.adjoint T ∘L T) x ∈ defectSubspace T := by
  have hEq : defectSubspace T =
      (CFC.sqrt (1 - ContinuousLinearMap.adjoint T ∘L T)).range.topologicalClosure := by
    rw [defectSubspace_def, topologicalClosure_range_cfc_sqrt (one_sub_adjoint_comp_nonneg hT)]
    refine topologicalClosure_range_eq_ker_orthogonal_of_adjoint_eq ?_
    rw [map_sub, adjoint_one_eq, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  rw [hEq]
  exact Submodule.le_topologicalClosure _ ⟨x, rfl⟩

end Defect

/-! ### 2. Universality of the backward shift for $C_{0\cdot}$ contractions -/

section Universality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Auxiliary telescoping identity: for a contraction $T$ with defect operator
$D = (I - T^* T)^{1/2}$, $\sum_{n=0}^{N-1} \|D T^n x\|^2 = \|x\|^2 - \|T^N x\|^2$. -/
private lemma sum_norm_defect_pow_sq {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) (x : H) (N : ℕ) :
    ∑ n ∈ Finset.range N,
        ‖CFC.sqrt (1 - ContinuousLinearMap.adjoint T ∘L T) ((T ^ n) x)‖ ^ 2 =
      ‖x‖ ^ 2 - ‖(T ^ N) x‖ ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, norm_defect_apply_sq hT]
    have hpow : T ((T ^ N) x) = (T ^ (N + 1)) x := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [hpow]
    ring

/-- **Universality of the backward shift**: every $C_{0\cdot}$ contraction $T$ on a complex
Hilbert space $H$ with defect index $\delta(T) \le d$ is unitarily equivalent to the restriction
of the backward shift $S^*$ on $\bigoplus_{j=1}^d H^2(\mathbb{D})$ to a closed $S^*$-invariant
subspace; equivalently, there is a linear isometry $V : H \to \bigoplus_{j=1}^d H^2(\mathbb{D})$
satisfying $V \circ T = S^* \circ V$. -/
theorem exists_isometry_intertwine_backwardShift
    {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1)
    (hc0 : ∀ x : H, Tendsto (fun n ↦ (T ^ n) x) atTop (𝓝 0))
    {d : ℕ} (hd : defectIndex T ≤ (d : Cardinal)) :
    ∃ V : H →ₗᵢ[ℂ] HardySum d,
      ∀ x : H, V (T x) = ContinuousLinearMap.adjoint (shiftOp d) (V x) := by
  have hdef_fin : defectIndex T < Cardinal.aleph0 :=
    hd.trans_lt (Cardinal.natCast_lt_aleph0 (n := d))
  have : FiniteDimensional ℂ ↥(defectSubspace T) :=
    finiteDimensional_defectSubspace_of_defectIndex_lt_aleph0 hdef_fin
  let r : ℕ := Module.finrank ℂ ↥(defectSubspace T)
  have hrd : r ≤ d := by
    have hrank : (r : Cardinal) = defectIndex T := by
      rw [defectIndex_def, Module.finrank_eq_rank]
    exact Nat.cast_le.mp (hrank.le.trans hd)
  let b : OrthonormalBasis (Fin r) ℂ ↥(defectSubspace T) :=
    stdOrthonormalBasis ℂ ↥(defectSubspace T)
  let e : Fin d → H := fun j ↦ if h : j.val < r then (b ⟨j.val, h⟩ : H) else 0
  have hparseval : ∀ y ∈ defectSubspace T,
      ∑ j : Fin d, ‖⟪e j, y⟫_ℂ‖ ^ 2 = ‖y‖ ^ 2 := by
    intro y hy
    let y' : defectSubspace T := ⟨y, hy⟩
    have hsum_eq : ∑ j : Fin d, ‖⟪e j, y⟫_ℂ‖ ^ 2 =
        ∑ k : Fin r, ‖⟪b k, y'⟫_ℂ‖ ^ 2 := by
      have h1 : ∑ j : Fin d, ‖⟪e j, y⟫_ℂ‖ ^ 2 =
          ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < r), ‖⟪e j, y⟫_ℂ‖ ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        have hnot : ¬ j.val < r := not_lt.mpr hj
        simp [e, hnot]
      rw [h1]
      symm
      refine Finset.sum_bij (fun (k : Fin r) _ ↦ (⟨k.val, lt_of_lt_of_le k.isLt hrd⟩ : Fin d))
        ?_ ?_ ?_ ?_
      · intro k _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact k.isLt
      · intro k₁ _ k₂ _ heq
        exact Fin.ext (congrArg (Fin.val : Fin d → ℕ) heq)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro k _
        simp [e, k.isLt]
        rfl
    rw [hsum_eq, b.sum_sq_norm_inner_right y']
    rfl
  let D : H →L[ℂ] H := CFC.sqrt (1 - ContinuousLinearMap.adjoint T ∘L T)
  have hHasSum_D : ∀ x : H, HasSum (fun n : ℕ ↦ ‖D ((T ^ n) x)‖ ^ 2) (‖x‖ ^ 2) := by
    intro x
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ sq_nonneg _)]
    have hlim : Tendsto (fun N : ℕ ↦ ‖x‖ ^ 2 - ‖(T ^ N) x‖ ^ 2) atTop
        (𝓝 (‖x‖ ^ 2 - ‖(0 : H)‖ ^ 2)) :=
      tendsto_const_nhds.sub (((hc0 x).norm.pow 2))
    rw [norm_zero, zero_pow two_ne_zero, sub_zero] at hlim
    exact hlim.congr fun N ↦ (sum_norm_defect_pow_sq hT x N).symm
  let coeff (x : H) (j : Fin d) (n : ℕ) : ℂ := ⟪e j, D ((T ^ n) x)⟫_ℂ
  have hSummable_coeff : ∀ (x : H) (j : Fin d), Summable (fun n : ℕ ↦ ‖coeff x j n‖ ^ 2) := by
    intro x j
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) (hHasSum_D x).summable
    have hmem : D ((T ^ n) x) ∈ defectSubspace T := defect_apply_mem_defectSubspace hT ((T ^ n) x)
    rw [← hparseval _ hmem]
    exact Finset.single_le_sum (f := fun k ↦ ‖coeff x k n‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hMemℓp : ∀ (x : H) (j : Fin d), Memℓp (coeff x j) 2 := by
    intro x j
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa [ENNReal.toReal_ofNat] using hSummable_coeff x j
  let seq (x : H) (j : Fin d) : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨coeff x j, hMemℓp x j⟩
  let coord (x : H) (j : Fin d) : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm (seq x j)
  have hcoord_add : ∀ (x y : H) (j : Fin d), coord (x + y) j = coord x j + coord y j := by
    intro x y j
    rw [← map_add]
    refine congrArg TauCeti.hardyBasis.repr.symm ?_
    ext n
    simp [seq, coeff, map_add, inner_add_right]
    rfl
  have hcoord_smul : ∀ (c : ℂ) (x : H) (j : Fin d), coord (c • x) j = c • coord x j := by
    intro c x j
    rw [← map_smul]
    refine congrArg TauCeti.hardyBasis.repr.symm ?_
    ext n
    simp [seq, coeff, map_smul, inner_smul_right]
  have hnorm_seq_sq : ∀ (x : H) (j : Fin d), ‖coord x j‖ ^ 2 = ∑' n : ℕ, ‖coeff x j n‖ ^ 2 := by
    intro x j
    rw [LinearIsometryEquiv.norm_map,
      lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (tsum_nonneg fun _ ↦ sq_nonneg _)]
    norm_num
    rfl
  let V : H →ₗᵢ[ℂ] HardySum d :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun j ↦ coord x j)
      map_add' := fun x y ↦ WithLp.ofLp_injective 2 (funext fun j ↦ hcoord_add x y j)
      map_smul' := fun c x ↦ WithLp.ofLp_injective 2 (funext fun j ↦ hcoord_smul c x j)
      norm_map' := fun x ↦ by
        rw [PiLp.norm_eq_of_L2]
        have hsum : ∑ j : Fin d, ‖coord x j‖ ^ 2 = ‖x‖ ^ 2 := by
          calc ∑ j : Fin d, ‖coord x j‖ ^ 2
              = ∑ j : Fin d, ∑' n : ℕ, ‖coeff x j n‖ ^ 2 :=
                Finset.sum_congr rfl fun j _ ↦ hnorm_seq_sq x j
            _ = ∑' n : ℕ, ∑ j : Fin d, ‖coeff x j n‖ ^ 2 :=
                (Summable.tsum_finsetSum fun j _ ↦ hSummable_coeff x j).symm
            _ = ∑' n : ℕ, ‖D ((T ^ n) x)‖ ^ 2 :=
                tsum_congr fun n ↦ hparseval _ (defect_apply_mem_defectSubspace hT _)
            _ = ‖x‖ ^ 2 := (hHasSum_D x).tsum_eq
        change √(∑ j : Fin d, ‖coord x j‖ ^ 2) = ‖x‖
        rw [hsum, Real.sqrt_sq (norm_nonneg x)] }
  refine ⟨V, fun x ↦ WithLp.ofLp_injective 2 (funext fun j ↦ ?_)⟩
  rw [adjoint_shiftOp_apply]
  apply TauCeti.hardyBasis.repr.injective
  ext k
  rw [TauCeti.hardyBasis_repr_hardyBackwardShift]
  change (TauCeti.hardyBasis.repr (coord (T x) j) : ℕ → ℂ) k =
    (TauCeti.hardyBasis.repr (coord x j) : ℕ → ℂ) (k + 1)
  simp only [coord, LinearIsometryEquiv.apply_symm_apply]
  change ⟪e j, D ((T ^ k) (T x))⟫_ℂ = ⟪e j, D ((T ^ (k + 1)) x)⟫_ℂ
  rw [pow_succ, mul_apply_eq_comp]

end Universality

/-! ### 3. Reduction of the finite-defect invariant subspace problem -/

section InvariantSubspace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Build a `ContinuousLinearEquiv` from a bijective `ContinuousLinearMap` via the Open Mapping
Theorem. -/
private def equivOfBijective {T : H →L[ℂ] H} (hbij : Function.Bijective T) : H ≃L[ℂ] H :=
  ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hbij.1)
    (LinearMap.range_eq_top.mpr hbij.2)

/-- If $T$ is a contraction with finite defect index, then $\mathrm{ran}(T)$ is closed. -/
private lemma isClosed_range_of_finite_defect {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1)
    (hdef : defectIndex T < Cardinal.aleph0) :
    IsClosed (LinearMap.range T.toLinearMap : Set H) := by
  let K : Submodule ℂ H := (1 - ContinuousLinearMap.adjoint T ∘L T).ker
  have hK_closed : IsClosed (K : Set H) := (1 - ContinuousLinearMap.adjoint T ∘L T).isClosed_ker
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have hIso : Isometry (T.comp K.subtypeL) := by
    refine AddMonoidHomClass.isometry_of_norm (T.comp K.subtypeL) fun x ↦ ?_
    have hD0 : CFC.sqrt (1 - ContinuousLinearMap.adjoint T ∘L T) (x : H) = 0 := by
      have hmem : (x : H) ∈ (CFC.sqrt (1 - ContinuousLinearMap.adjoint T ∘L T)).ker := by
        rw [ker_cfc_sqrt (one_sub_adjoint_comp_nonneg hT)]
        exact x.2
      exact hmem
    have hsq := norm_defect_apply_sq hT (x : H)
    rw [hD0, norm_zero, zero_pow two_ne_zero] at hsq
    have hsq_eq : ‖T (x : H)‖ ^ 2 = ‖(x : H)‖ ^ 2 := by linarith
    have hnorm : ‖T (x : H)‖ = ‖(x : H)‖ := by
      nlinarith [norm_nonneg (T (x : H)), norm_nonneg (x : H)]
    exact hnorm
  have hmapK_closed : IsClosed ((K.map T.toLinearMap : Submodule ℂ H) : Set H) := by
    have hset : (K.map T.toLinearMap : Set H) = Set.range (T.comp K.subtypeL) := by
      ext y
      simp only [SetLike.mem_coe, Submodule.mem_map, ContinuousLinearMap.coe_coe, Set.mem_range,
        ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
        Subtype.exists]
      exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩
    rw [hset]
    exact hIso.isClosedEmbedding.isClosed_range
  have hKorth_eq : Kᗮ = defectSubspace T := by
    rw [defectSubspace_def]
    symm
    refine topologicalClosure_range_eq_ker_orthogonal_of_adjoint_eq ?_
    rw [map_sub, adjoint_one_eq, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  have : FiniteDimensional ℂ ↥(defectSubspace T) :=
    finiteDimensional_defectSubspace_of_defectIndex_lt_aleph0 hdef
  have : FiniteDimensional ℂ ↥Kᗮ := by rw [hKorth_eq]; infer_instance
  have : FiniteDimensional ℂ ↥(Kᗮ.map T.toLinearMap) :=
    Module.Finite.map Kᗮ T.toLinearMap
  have hrange_eq : LinearMap.range T.toLinearMap =
      K.map T.toLinearMap ⊔ Kᗮ.map T.toLinearMap := by
    rw [← Submodule.map_sup, Submodule.sup_orthogonal_of_hasOrthogonalProjection,
      Submodule.map_top]
  rw [hrange_eq]
  exact Submodule.isClosed_sup_finiteDimensional _ _ hmapK_closed

/-- If $T$ is bijective, then $\delta(T^*) = \delta(T)$. -/
private lemma defectIndex_adjoint_eq_of_bijective {T : H →L[ℂ] H}
    (hbij : Function.Bijective T) :
    defectIndex (ContinuousLinearMap.adjoint T) = defectIndex T := by
  let e : H ≃L[ℂ] H := equivOfBijective hbij
  have he_apply : ∀ x : H, e x = T x := fun _ ↦ rfl
  have halg : 1 - ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint T) ∘L
      ContinuousLinearMap.adjoint T =
      T ∘L (1 - ContinuousLinearMap.adjoint T ∘L T) ∘L (e.symm : H →L[ℂ] H) := by
    rw [ContinuousLinearMap.adjoint_adjoint]
    ext x
    change x - T (ContinuousLinearMap.adjoint T x) =
      T (e.symm x - ContinuousLinearMap.adjoint T (T (e.symm x)))
    rw [map_sub, ← he_apply (e.symm x), e.apply_symm_apply]
  have hrange : (1 - ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint T) ∘L
      ContinuousLinearMap.adjoint T).range =
      (1 - ContinuousLinearMap.adjoint T ∘L T).range.map T.toLinearMap := by
    rw [halg]
    ext y
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Submodule.mem_map,
      ContinuousLinearMap.comp_apply]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(1 - ContinuousLinearMap.adjoint T ∘L T) (e.symm x), ⟨e.symm x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      refine ⟨T z, ?_⟩
      change T ((1 - ContinuousLinearMap.adjoint T ∘L T) (e.symm (T z))) = _
      rw [← he_apply z, e.symm_apply_apply]
  have hsub : defectSubspace (ContinuousLinearMap.adjoint T) =
      (defectSubspace T).map e.toLinearEquiv.toLinearMap := by
    rw [defectSubspace_def, defectSubspace_def, hrange]
    apply SetLike.coe_injective
    have hmap_eq : ((1 - ContinuousLinearMap.adjoint T ∘L T).range.map T.toLinearMap : Set H) =
        (e : H → H) '' ((1 - ContinuousLinearMap.adjoint T ∘L T).range : Set H) := by
      ext y; simp [he_apply]
    have hmap_cl :
        (((1 - ContinuousLinearMap.adjoint T ∘L T).range.topologicalClosure.map
          e.toLinearEquiv.toLinearMap : Submodule ℂ H) : Set H) =
        (e : H → H) '' closure ((1 - ContinuousLinearMap.adjoint T ∘L T).range : Set H) := by
      ext y; simp
    rw [Submodule.topologicalClosure_coe, hmap_eq, hmap_cl]
    exact (e.toHomeomorph.image_closure _).symm
  rw [defectIndex_def, defectIndex_def, hsub]
  exact LinearEquiv.rank_eq (e.toLinearEquiv.submoduleMap (defectSubspace T)).symm

/-- For a contraction $T$, the sequence $n \mapsto (T^*)^n T^n$ converges in the strong operator
topology to a positive operator $A$ satisfying $T^* A T = A$ and $T(\ker A) \subseteq \ker A$. -/
private lemma exists_sotLimit_pow_adjoint_comp_pow {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    ∃ A : H →L[ℂ] H, 0 ≤ A ∧
      (∀ x : H, Tendsto (fun n : ℕ ↦ ((ContinuousLinearMap.adjoint T ^ n) ∘L (T ^ n)) x)
        atTop (𝓝 (A x))) ∧
      ContinuousLinearMap.adjoint T ∘L A ∘L T = A ∧
      ∀ x ∈ A.ker, T x ∈ A.ker := by
  let F : ℕ → H →L[ℂ] H := fun n ↦ (ContinuousLinearMap.adjoint T ^ n) ∘L (T ^ n)
  have hF_sa : ∀ n, IsSelfAdjoint (F n) := by
    intro n
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    change ContinuousLinearMap.adjoint ((ContinuousLinearMap.adjoint T ^ n) ∘L (T ^ n)) =
      (ContinuousLinearMap.adjoint T ^ n) ∘L (T ^ n)
    rw [ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.star_eq_adjoint, star_pow, star_pow,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_adjoint]
  have hF_inner : ∀ (n : ℕ) (x : H), ⟪F n x, x⟫_ℂ = (‖(T ^ n) x‖ ^ 2 : ℂ) := by
    intro n x
    change ⟪(ContinuousLinearMap.adjoint T ^ n) ((T ^ n) x), x⟫_ℂ = _
    have hadj : ContinuousLinearMap.adjoint (T ^ n) = ContinuousLinearMap.adjoint T ^ n := by
      rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint]
    rw [← hadj, ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
    rfl
  have hpow_le : ∀ n : ℕ, ‖T ^ n‖ ≤ 1 := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]
      change ‖ContinuousLinearMap.id ℂ H‖ ≤ 1
      exact ContinuousLinearMap.norm_id_le
    | succ n ih =>
      rw [pow_succ']
      calc ‖T * T ^ n‖ ≤ ‖T‖ * ‖T ^ n‖ := norm_mul_le T (T ^ n)
        _ ≤ 1 * 1 := mul_le_mul hT ih (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have hF_norm : ∀ n : ℕ, ‖F n‖ ≤ 1 := by
    intro n
    have hadj : ContinuousLinearMap.adjoint (T ^ n) = ContinuousLinearMap.adjoint T ^ n := by
      rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint]
    calc ‖F n‖ ≤ ‖ContinuousLinearMap.adjoint T ^ n‖ * ‖T ^ n‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖T ^ n‖ * ‖T ^ n‖ := by rw [← hadj, ContinuousLinearMap.adjoint.norm_map]
      _ ≤ 1 * 1 := mul_le_mul (hpow_le n) (hpow_le n) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hnorm_anti : ∀ x : H, Antitone (fun n : ℕ ↦ ‖(T ^ n) x‖ ^ 2) := by
    intro x
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have hstep : ‖(T ^ (n + 1)) x‖ ≤ ‖(T ^ n) x‖ := by
      rw [pow_succ', mul_apply_eq_comp]
      calc ‖T ((T ^ n) x)‖ ≤ ‖T‖ * ‖(T ^ n) x‖ := ContinuousLinearMap.le_opNorm T _
        _ ≤ 1 * ‖(T ^ n) x‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg _)
        _ = ‖(T ^ n) x‖ := one_mul _
    exact pow_le_pow_left₀ (norm_nonneg _) hstep 2
  have hdiff_bound : ∀ {m n : ℕ} (_ : m ≤ n) (x : H),
      ‖F m x - F n x‖ ^ 2 ≤ ‖(T ^ m) x‖ ^ 2 - ‖(T ^ n) x‖ ^ 2 := by
    intro m n hmn x
    let B : H →L[ℂ] H := F m - F n
    have hB_nonneg : 0 ≤ B := by
      rw [ContinuousLinearMap.nonneg_iff_isPositive]
      refine ⟨isSymmetric_of_isSelfAdjoint ((hF_sa m).sub (hF_sa n)), fun y ↦ ?_⟩
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, inner_sub_left, map_sub,
        hF_inner m y, hF_inner n y]
      simp only [← Complex.ofReal_pow, RCLike.re_to_complex, Complex.ofReal_re, sub_nonneg]
      exact hnorm_anti y hmn
    have hS_norm : ∀ y : H, ‖CFC.sqrt B y‖ ≤ ‖y‖ := by
      intro y
      have hsq : ‖CFC.sqrt B y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [norm_cfc_sqrt_apply_sq hB_nonneg y, sub_apply, inner_sub_left,
          map_sub, hF_inner m y, hF_inner n y]
        simp only [← Complex.ofReal_pow, RCLike.re_to_complex, Complex.ofReal_re]
        have hle_m : ‖(T ^ m) y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
          have := hnorm_anti y (Nat.zero_le m)
          simpa using this
        linarith [sq_nonneg ‖(T ^ n) y‖]
      nlinarith [norm_nonneg (CFC.sqrt B y), norm_nonneg y]
    have hcomp : CFC.sqrt B (CFC.sqrt B x) = B x :=
      congrArg (fun S : H →L[ℂ] H ↦ S x) (cfc_sqrt_comp_self hB_nonneg)
    calc ‖F m x - F n x‖ ^ 2 = ‖B x‖ ^ 2 := rfl
      _ = ‖CFC.sqrt B (CFC.sqrt B x)‖ ^ 2 := by rw [← hcomp]
      _ ≤ ‖CFC.sqrt B x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hS_norm (CFC.sqrt B x)) 2
      _ = RCLike.re ⟪B x, x⟫_ℂ := norm_cfc_sqrt_apply_sq hB_nonneg x
      _ = ‖(T ^ m) x‖ ^ 2 - ‖(T ^ n) x‖ ^ 2 := by
        rw [sub_apply, inner_sub_left, map_sub, hF_inner m x, hF_inner n x]
        simp [← Complex.ofReal_pow]
  have hCauchy : ∀ x : H, CauchySeq (fun n : ℕ ↦ F n x) := by
    intro x
    have hconv : ∃ L : ℝ, Tendsto (fun n : ℕ ↦ ‖(T ^ n) x‖ ^ 2) atTop (𝓝 L) :=
      ⟨⨅ n, ‖(T ^ n) x‖ ^ 2,
        tendsto_atTop_ciInf (hnorm_anti x) ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩⟩
    have hcR : CauchySeq (fun n : ℕ ↦ ‖(T ^ n) x‖ ^ 2) := hconv.choose_spec.cauchySeq
    rw [Metric.cauchySeq_iff] at hcR ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcR (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hsq_lt : ‖F m x - F n x‖ ^ 2 < ε ^ 2 := by
      rcases le_total m n with hmn | hnm
      · calc ‖F m x - F n x‖ ^ 2 ≤ ‖(T ^ m) x‖ ^ 2 - ‖(T ^ n) x‖ ^ 2 := hdiff_bound hmn x
          _ ≤ |‖(T ^ m) x‖ ^ 2 - ‖(T ^ n) x‖ ^ 2| := le_abs_self _
          _ = dist (‖(T ^ m) x‖ ^ 2) (‖(T ^ n) x‖ ^ 2) := (Real.dist_eq _ _).symm
          _ < ε ^ 2 := hN m hm n hn
      · rw [norm_sub_rev]
        calc ‖F n x - F m x‖ ^ 2 ≤ ‖(T ^ n) x‖ ^ 2 - ‖(T ^ m) x‖ ^ 2 := hdiff_bound hnm x
          _ ≤ |‖(T ^ n) x‖ ^ 2 - ‖(T ^ m) x‖ ^ 2| := le_abs_self _
          _ = dist (‖(T ^ n) x‖ ^ 2) (‖(T ^ m) x‖ ^ 2) := (Real.dist_eq _ _).symm
          _ < ε ^ 2 := hN n hn m hm
    nlinarith [norm_nonneg (F m x - F n x)]
  have hex_lim : ∀ x : H, ∃ y : H, Tendsto (fun n : ℕ ↦ F n x) atTop (𝓝 y) :=
    fun x ↦ cauchySeq_tendsto_of_complete (hCauchy x)
  let A_fun : H → H := fun x ↦ (hex_lim x).choose
  have hlim_fun : ∀ x : H, Tendsto (fun n : ℕ ↦ F n x) atTop (𝓝 (A_fun x)) :=
    fun x ↦ (hex_lim x).choose_spec
  let A : H →L[ℂ] H :=
    LinearMap.mkContinuous
      { toFun := A_fun
        map_add' := fun x y ↦
          tendsto_nhds_unique (hlim_fun (x + y))
            (((hlim_fun x).add (hlim_fun y)).congr fun n ↦ (map_add (F n) x y).symm)
        map_smul' := fun c x ↦
          tendsto_nhds_unique (hlim_fun (c • x))
            (((hlim_fun x).const_smul c).congr fun n ↦ (map_smul (F n) c x).symm) }
      1 (fun x ↦ by
        rw [one_mul]
        refine le_of_tendsto (hlim_fun x).norm (Eventually.of_forall fun n ↦ ?_)
        calc ‖F n x‖ ≤ ‖F n‖ * ‖x‖ := ContinuousLinearMap.le_opNorm (F n) x
          _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hF_norm n) (norm_nonneg x)
          _ = ‖x‖ := one_mul _)
  have hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ F n x) atTop (𝓝 (A x)) := hlim_fun
  have hA_sa : IsSelfAdjoint A := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    have h1 : Tendsto (fun n ↦ ⟪F n x, y⟫_ℂ) atTop (𝓝 ⟪A x, y⟫_ℂ) :=
      (Continuous.inner continuous_id continuous_const).tendsto (A x) |>.comp (hlim x)
    have h2 : Tendsto (fun n ↦ ⟪x, F n y⟫_ℂ) atTop (𝓝 ⟪x, A y⟫_ℂ) :=
      (Continuous.inner continuous_const continuous_id).tendsto (A y) |>.comp (hlim y)
    have hEq : ∀ n, ⟪F n x, y⟫_ℂ = ⟪x, F n y⟫_ℂ := by
      intro n
      have hsa : ContinuousLinearMap.adjoint (F n) = F n := by
        rw [← ContinuousLinearMap.star_eq_adjoint]; exact (hF_sa n).star_eq
      rw [← ContinuousLinearMap.adjoint_inner_right, hsa]
    exact (tendsto_nhds_unique (h1.congr hEq) h2).symm
  have h0A : 0 ≤ A := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    refine ⟨isSymmetric_of_isSelfAdjoint hA_sa, fun x ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    have h1 : Tendsto (fun n ↦ RCLike.re ⟪F n x, x⟫_ℂ) atTop (𝓝 (RCLike.re ⟪A x, x⟫_ℂ)) :=
      (Complex.continuous_re.comp (Continuous.inner continuous_id continuous_const)).tendsto
        (A x) |>.comp (hlim x)
    refine ge_of_tendsto h1 (Eventually.of_forall fun n ↦ ?_)
    rw [hF_inner n x]
    simp [← Complex.ofReal_pow]
  have hTAT : ContinuousLinearMap.adjoint T ∘L A ∘L T = A := by
    ext x
    have h1 : Tendsto (fun n : ℕ ↦ F (n + 1) x) atTop (𝓝 (A x)) :=
      (hlim x).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n : ℕ ↦ ContinuousLinearMap.adjoint T (F n (T x))) atTop
        (𝓝 (ContinuousLinearMap.adjoint T (A (T x)))) :=
      (ContinuousLinearMap.adjoint T).continuous.continuousAt.tendsto.comp (hlim (T x))
    have hEq : ∀ n, F (n + 1) x = ContinuousLinearMap.adjoint T (F n (T x)) := by
      intro n
      simp only [F, ContinuousLinearMap.comp_apply]
      rw [pow_succ' (ContinuousLinearMap.adjoint T), pow_succ T, mul_apply_eq_comp,
        mul_apply_eq_comp]
    exact tendsto_nhds_unique (h2.congr fun n ↦ (hEq n).symm) h1
  have hker_inv : ∀ x ∈ A.ker, T x ∈ A.ker := by
    intro x hx
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
    have hsq : ‖CFC.sqrt A (T x)‖ ^ 2 = 0 := by
      rw [norm_cfc_sqrt_apply_sq h0A, ← ContinuousLinearMap.adjoint_inner_left]
      have htx : ContinuousLinearMap.adjoint T (A (T x)) = A x :=
        congrArg (fun S : H →L[ℂ] H ↦ S x) hTAT
      rw [htx, hx, inner_zero_left, map_zero]
    have hsqrt0 : CFC.sqrt A (T x) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hcomp : CFC.sqrt A (CFC.sqrt A (T x)) = A (T x) :=
      congrArg (fun S : H →L[ℂ] H ↦ S (T x)) (cfc_sqrt_comp_self h0A)
    rw [← hcomp, hsqrt0, map_zero]
  exact ⟨A, h0A, hlim, hTAT, hker_inv⟩

/-- Reduction for a $C_{0\cdot}$ contraction of finite defect using the no-maximal-subspace
hypothesis on finite-index Hardy shifts. -/
private lemma exists_nontrivial_invariant_subspace_of_c0
    (hH : 2 ≤ Module.rank ℂ H) {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1)
    (hdef : defectIndex T < Cardinal.aleph0)
    (hc0 : ∀ x : H, Tendsto (fun n ↦ (T ^ n) x) atTop (𝓝 0))
    (hNoMax : ∀ (d : ℕ) (_ : 0 < d) (N : Submodule ℂ (HardySum d)),
      IsShiftInvariant N → N ≠ ⊤ → 2 ≤ Module.rank ℂ ↥Nᗮ →
        ∃ M : Submodule ℂ (HardySum d), IsShiftInvariant M ∧ N < M ∧ M < ⊤) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M := by
  obtain ⟨d, hd_eq⟩ := Cardinal.lt_aleph0.mp hdef
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_zero : d = 0 := Nat.eq_zero_of_not_pos hd0
    have hdef0 : defectIndex T = 0 := by rw [hd_eq, hd_zero, Nat.cast_zero]
    have hsub_bot : defectSubspace T = ⊥ := by
      rw [defectIndex_def] at hdef0
      let b := Module.Basis.ofVectorSpace ℂ ↥(defectSubspace T)
      have hmk0 : Cardinal.mk (Module.Basis.ofVectorSpaceIndex ℂ ↥(defectSubspace T)) = 0 := by
        rwa [b.mk_eq_rank'']
      have : IsEmpty (Module.Basis.ofVectorSpaceIndex ℂ ↥(defectSubspace T)) :=
        Cardinal.mk_eq_zero_iff.mp hmk0
      refine eq_bot_iff.mpr fun x hx ↦ ?_
      have h0 : (⟨x, hx⟩ : defectSubspace T) = 0 := b.repr.injective (by ext i; exact isEmptyElim i)
      exact congrArg Subtype.val h0
    have hIso : ∀ x : H, ‖T x‖ = ‖x‖ := by
      intro x
      have hD0 : CFC.sqrt (1 - ContinuousLinearMap.adjoint T ∘L T) x = 0 := by
        have hmem := defect_apply_mem_defectSubspace hT x
        rw [hsub_bot, Submodule.mem_bot] at hmem
        exact hmem
      have hsq := norm_defect_apply_sq hT x
      rw [hD0, norm_zero, zero_pow two_ne_zero] at hsq
      nlinarith [norm_nonneg (T x), norm_nonneg x]
    have hpow_norm : ∀ (n : ℕ) (x : H), ‖(T ^ n) x‖ = ‖x‖ := by
      intro n x
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_apply_eq_comp, hIso, ih]
    have hNontriv : Nontrivial H := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have hr0 : Module.rank ℂ H = 0 := rank_subsingleton' ℂ H
      rw [hr0] at hH
      exact absurd hH (by norm_num)
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hlim_norm : Tendsto (fun n ↦ ‖(T ^ n) x‖) atTop (𝓝 0) := by
      simpa using (hc0 x).norm
    have hlim_const : Tendsto (fun n ↦ ‖(T ^ n) x‖) atTop (𝓝 ‖x‖) := by
      simpa only [hpow_norm] using tendsto_const_nhds
    have h0 : ‖x‖ = 0 := tendsto_nhds_unique hlim_const hlim_norm
    exact hx (norm_eq_zero.mp h0)
  obtain ⟨V, hV⟩ := exists_isometry_intertwine_backwardShift hT hc0 hd_eq.le
  let R : Submodule ℂ (HardySum d) := LinearMap.range V.toLinearMap
  have hR_closed : IsClosed (R : Set (HardySum d)) := by
    change IsClosed (Set.range V)
    exact V.isometry.isClosedEmbedding.isClosed_range
  have : CompleteSpace R := hR_closed.completeSpace_coe
  let N : Submodule ℂ (HardySum d) := Rᗮ
  have hN_inv : IsShiftInvariant N := by
    rw [isShiftInvariant_iff]
    refine ⟨Submodule.isClosed_orthogonal R, fun y hy ↦ ?_⟩
    rw [Submodule.mem_orthogonal] at hy ⊢
    rintro _ ⟨x, rfl⟩
    change ⟪V x, shiftOp d y⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_left, ← hV x]
    exact hy (V (T x)) ⟨T x, rfl⟩
  have hN_orth : Nᗮ = R := Submodule.orthogonal_orthogonal R
  have hN_rank : 2 ≤ Module.rank ℂ ↥Nᗮ := by
    rw [hN_orth]
    have heq : H ≃ₗ[ℂ] ↥R := LinearEquiv.ofInjective V.toLinearMap V.injective
    have hlift := LinearEquiv.lift_rank_eq heq
    have h2 : Cardinal.lift.{0} (2 : Cardinal) ≤ Cardinal.lift.{0} (Module.rank ℂ H) :=
      Cardinal.lift_le.mpr hH
    rw [hlift] at h2
    simpa using h2
  have hN_top : N ≠ ⊤ := by
    intro htop
    have hbot : Nᗮ = ⊥ := by rw [htop, Submodule.top_orthogonal_eq_bot]
    rw [hbot, rank_bot] at hN_rank
    exact absurd hN_rank (by norm_num)
  obtain ⟨M', hM'_inv, hNM', hM'_top⟩ := hNoMax d hd_pos N hN_inv hN_top hN_rank
  rw [isShiftInvariant_iff] at hM'_inv
  have : CompleteSpace M' := hM'_inv.1.completeSpace_coe
  let M : Submodule ℂ H := M'ᗮ.comap V.toLinearMap
  refine ⟨M, (Submodule.isClosed_orthogonal M').preimage V.continuous, ?_, ?_, ?_⟩
  · intro hbot
    have hM'orth_ne : M'ᗮ ≠ ⊥ := by
      intro h0
      have htop : M' = ⊤ := by
        rw [← Submodule.orthogonal_orthogonal M', h0, Submodule.bot_orthogonal_eq_top]
      exact hM'_top.ne htop
    have hM'orth_le : M'ᗮ ≤ R := by
      rw [← hN_orth]
      exact Submodule.orthogonal_le hNM'.le
    obtain ⟨z, hzM', hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM'orth_ne
    obtain ⟨x, rfl⟩ := hM'orth_le hzM'
    have hxM : x ∈ M := hzM'
    rw [hbot, Submodule.mem_bot] at hxM
    exact hz0 (by simp [hxM])
  · intro htop
    have hR_le : R ≤ M'ᗮ := by
      rintro _ ⟨x, rfl⟩
      have hx : x ∈ M := htop ▸ Submodule.mem_top
      exact hx
    have hM'_le : M' ≤ N := by
      rw [← Submodule.orthogonal_orthogonal M']
      exact Submodule.orthogonal_le hR_le
    exact not_le_of_gt hNM' hM'_le
  · intro x hx
    change V (T x) ∈ M'ᗮ
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [hV x, ContinuousLinearMap.adjoint_inner_right]
    exact hx (shiftOp d y) (hM'_inv.2 y hy)

/-- If $X$ has dense range and $S$ is surjective with $\|X (S x)\| = \|X x\|$ for all $x$, then
there exists a unitary operator $U$ satisfying $U \circ X = X \circ S$. -/
private lemma exists_unitary_intertwine_of_dense_range {X S : H →L[ℂ] H}
    (hX_dense : Dense (Set.range X)) (hS_surj : Function.Surjective S)
    (hnorm : ∀ x : H, ‖X (S x)‖ = ‖X x‖) :
    ∃ U : H →L[ℂ] H,
      U ∘L X = X ∘L S ∧
      ContinuousLinearMap.adjoint U ∘L U = 1 ∧
      U ∘L ContinuousLinearMap.adjoint U = 1 := by
  let R : Submodule ℂ H := LinearMap.range X.toLinearMap
  have hwell : ∀ x y : H, X x = X y → X (S x) = X (S y) := by
    intro x y hxy
    have h0 : ‖X (S (x - y))‖ = 0 := by
      rw [hnorm (x - y), map_sub, hxy, sub_self, norm_zero]
    rw [map_sub, map_sub, norm_eq_zero, sub_eq_zero] at h0
    exact h0
  let mkR : H → R := fun x ↦ ⟨X x, ⟨x, rfl⟩⟩
  let U₀_fun : R → H := fun z ↦ X (S z.2.choose)
  have hU₀_apply : ∀ x : H, U₀_fun (mkR x) = X (S x) := by
    intro x
    exact hwell _ _ (mkR x).2.choose_spec
  have hU₀_norm : ∀ z : R, ‖U₀_fun z‖ = ‖(z : H)‖ := by
    intro z
    obtain ⟨x, hx⟩ := z.2
    have hz : z = mkR x := Subtype.ext hx.symm
    rw [hz, hU₀_apply x, hnorm x]
  let U₀ : R →L[ℂ] H :=
    LinearMap.mkContinuous
      { toFun := U₀_fun
        map_add' := by
          intro u v
          obtain ⟨x, hx⟩ := u.2
          obtain ⟨y, hy⟩ := v.2
          have hu : u = mkR x := Subtype.ext hx.symm
          have hv : v = mkR y := Subtype.ext hy.symm
          have huv : mkR x + mkR y = mkR (x + y) := Subtype.ext (map_add X x y).symm
          rw [hu, hv, huv, hU₀_apply, hU₀_apply, hU₀_apply, map_add, map_add]
        map_smul' := by
          intro c u
          obtain ⟨x, hx⟩ := u.2
          have hu : u = mkR x := Subtype.ext hx.symm
          have hcu : c • mkR x = mkR (c • x) := Subtype.ext (map_smul X c x).symm
          rw [hu, hcu, hU₀_apply, hU₀_apply, map_smul, map_smul]
          rfl }
      1 (fun z ↦ by rw [one_mul]; exact (hU₀_norm z).le)
  have hdense : DenseRange R.subtypeL := by
    have hset : Set.range R.subtypeL = Set.range X := by
      ext y
      simp only [Set.mem_range, Submodule.coe_subtypeL, Submodule.coe_subtype, Subtype.exists,
        R, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
      exact ⟨fun ⟨_, ⟨x, hx⟩, hxy⟩ ↦ ⟨x, hxy ▸ hx⟩, fun ⟨x, hx⟩ ↦ ⟨y, ⟨x, hx⟩, rfl⟩⟩
    rw [DenseRange, hset]
    exact hX_dense
  have hUI : IsUniformInducing R.subtypeL := Isometry.isUniformInducing fun _ _ ↦ rfl
  let U : H →L[ℂ] H := U₀.extend R.subtypeL
  have hUX : U ∘L X = X ∘L S := by
    ext x
    change U (R.subtypeL (mkR x)) = X (S x)
    rw [ContinuousLinearMap.extend_eq U₀ hdense hUI]
    exact hU₀_apply x
  have hU_norm : ∀ z : H, ‖U z‖ = ‖z‖ := by
    have hEq : (fun w : H ↦ ‖U w‖) = (fun w : H ↦ ‖w‖) :=
      Continuous.ext_on hdense (by fun_prop) (by fun_prop) <| by
        rintro _ ⟨w, rfl⟩
        change ‖U (R.subtypeL w)‖ = ‖(w : H)‖
        rw [ContinuousLinearMap.extend_eq U₀ hdense hUI]
        exact hU₀_norm w
    exact fun z ↦ congrFun hEq z
  have hU_iso : Isometry U := AddMonoidHomClass.isometry_of_norm U hU_norm
  have hU_adj_comp : ContinuousLinearMap.adjoint U ∘L U = 1 := by
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, one_apply_eq_self]
    exact (LinearIsometry.inner_map_map
      { toLinearMap := U.toLinearMap, norm_map' := hU_norm } x y)
  have hU_surj : Function.Surjective U := by
    have hcl : IsClosed (Set.range U) := hU_iso.isClosedEmbedding.isClosed_range
    have hsub : Set.range X ⊆ Set.range U := by
      rintro _ ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := hS_surj y
      refine ⟨X x, ?_⟩
      exact congrArg (fun T : H →L[ℂ] H ↦ T x) hUX
    have htop : Set.range U = Set.univ := by
      rw [← hcl.closure_eq]
      exact Set.eq_univ_of_subset (closure_mono hsub) hX_dense.closure_eq
    intro y
    have hy : y ∈ Set.range U := htop.symm ▸ Set.mem_univ y
    exact hy
  have hU_comp_adj : U ∘L ContinuousLinearMap.adjoint U = 1 := by
    ext y
    obtain ⟨x, rfl⟩ := hU_surj y
    have h1 : ContinuousLinearMap.adjoint U (U x) = x :=
      congrArg (fun T : H →L[ℂ] H ↦ T x) hU_adj_comp
    simp [h1]
  exact ⟨U, hUX, hU_adj_comp, hU_comp_adj⟩

/-- Every contraction $T$ with finite defect index $\delta(T) < \infty$ on a complex Hilbert space
$H$ of dimension at least $2$ has a nontrivial closed invariant subspace, assuming every closed
$S$-invariant subspace of $\bigoplus_{j=1}^d H^2(\mathbb{D})$ of codimension at least $2$ is
properly contained in a proper closed $S$-invariant subspace. -/
theorem exists_nontrivial_invariant_subspace_of_no_maximal
    (hH : 2 ≤ Module.rank ℂ H) {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1)
    (hdef : defectIndex T < Cardinal.aleph0)
    (hNoMax : ∀ (d : ℕ) (_ : 0 < d) (N : Submodule ℂ (HardySum d)),
      IsShiftInvariant N → N ≠ ⊤ → 2 ≤ Module.rank ℂ ↥Nᗮ →
        ∃ M : Submodule ℂ (HardySum d), IsShiftInvariant M ∧ N < M ∧ M < ⊤) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M := by
  have hNontrivH : Nontrivial H := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hr0 : Module.rank ℂ H = 0 := rank_subsingleton' ℂ H
    rw [hr0] at hH
    exact absurd hH (by norm_num)
  -- Case 1: T is a scalar multiple of the identity.
  by_cases hscalar : ∃ c : ℂ, T = c • (1 : H →L[ℂ] H)
  · rcases hscalar with ⟨c, rfl⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    let M : Submodule ℂ H := Submodule.span ℂ {x}
    refine ⟨M, Submodule.isClosed_of_finiteDimensional M, ?_, ?_, ?_⟩
    · intro hbot
      have hmem : x ∈ M := Submodule.subset_span (Set.mem_singleton x)
      rw [hbot, Submodule.mem_bot] at hmem
      exact hx hmem
    · intro htop
      have hle1 : Module.rank ℂ ↥M ≤ 1 := by
        simpa using rank_span_le (R := ℂ) ({x} : Set H)
      have hrankH : Module.rank ℂ H = Module.rank ℂ ↥M := by
        rw [htop, rank_top]
      rw [hrankH] at hH
      exact absurd (hH.trans hle1) (by norm_num)
    · intro y hy
      simp only [smul_apply, one_apply_eq_self]
      exact M.smul_mem c hy
  have hT_ne : T ≠ 0 := fun h0 ↦ hscalar ⟨0, by simp [h0]⟩
  -- Case 2: T is not bijective.
  by_cases hbij : Function.Bijective T
  swap
  · by_cases hker : T.ker ≠ ⊥
    · refine ⟨T.ker, T.isClosed_ker, hker, ?_, ?_⟩
      · intro htop
        apply hT_ne
        ext x
        have hx : x ∈ T.ker := htop ▸ Submodule.mem_top
        exact hx
      · intro x hx
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
        rw [hx, map_zero]
    · push Not at hker
      have hinj : Function.Injective T := LinearMap.ker_eq_bot.mp hker
      have hnsurj : ¬ Function.Surjective T := fun hsurj ↦ hbij ⟨hinj, hsurj⟩
      have hrange_ne_top : LinearMap.range T.toLinearMap ≠ ⊤ := by
        intro htop
        apply hnsurj
        intro y
        have hy : y ∈ LinearMap.range T.toLinearMap := htop ▸ Submodule.mem_top
        exact hy
      refine ⟨LinearMap.range T.toLinearMap, isClosed_range_of_finite_defect hT hdef, ?_,
        hrange_ne_top, fun y _ ↦ ⟨y, rfl⟩⟩
      intro hbot
      apply hT_ne
      ext x
      have hx : T x ∈ LinearMap.range T.toLinearMap := ⟨x, rfl⟩
      rw [hbot, Submodule.mem_bot] at hx
      exact hx
  -- Case 3: T is bijective and non-scalar.
  have hTadj_norm : ‖ContinuousLinearMap.adjoint T‖ ≤ 1 := by
    rwa [ContinuousLinearMap.adjoint.norm_map]
  have hdef_adj : defectIndex (ContinuousLinearMap.adjoint T) < Cardinal.aleph0 := by
    rwa [defectIndex_adjoint_eq_of_bijective hbij]
  obtain ⟨A, h0A, hlimA, hTAT, hkerA_inv⟩ := exists_sotLimit_pow_adjoint_comp_pow hT
  obtain ⟨A', h0A', hlimA', hT'A'T', hkerA'_inv⟩ :=
    exists_sotLimit_pow_adjoint_comp_pow hTadj_norm
  -- Subcase 3a: A = 0 (C_{0·} contraction).
  by_cases hA0 : A = 0
  · have hc0 : ∀ x : H, Tendsto (fun n ↦ (T ^ n) x) atTop (𝓝 0) := by
      intro x
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsq_lim : Tendsto (fun n ↦ ‖(T ^ n) x‖ ^ 2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n ↦
            RCLike.re ⟪((ContinuousLinearMap.adjoint T ^ n) ∘L (T ^ n)) x, x⟫_ℂ)
            atTop (𝓝 (RCLike.re ⟪A x, x⟫_ℂ)) :=
          (Complex.continuous_re.comp (Continuous.inner continuous_id continuous_const)).tendsto
            (A x) |>.comp (hlimA x)
        rw [hA0, zero_apply, inner_zero_left, map_zero] at h1
        refine h1.congr fun n ↦ ?_
        have hadj : ContinuousLinearMap.adjoint (T ^ n) = ContinuousLinearMap.adjoint T ^ n := by
          rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint]
        change RCLike.re ⟪(ContinuousLinearMap.adjoint T ^ n) ((T ^ n) x), x⟫_ℂ = ‖(T ^ n) x‖ ^ 2
        rw [← hadj, ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
        simp [← Complex.ofReal_pow]
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
    exact exists_nontrivial_invariant_subspace_of_c0 hH hT hdef hc0 hNoMax
  -- Subcase 3b: A ≠ 0 and ker A ≠ ⊥.
  by_cases hkerA : A.ker ≠ ⊥
  · refine ⟨A.ker, A.isClosed_ker, hkerA, ?_, hkerA_inv⟩
    intro htop
    apply hA0
    ext x
    have hx : x ∈ A.ker := htop ▸ Submodule.mem_top
    exact hx
  -- Subcase 3c: A' = 0 (C_{·0} contraction; pass to T*).
  by_cases hA'0 : A' = 0
  · have hc0' : ∀ x : H, Tendsto (fun n ↦ (ContinuousLinearMap.adjoint T ^ n) x) atTop (𝓝 0) := by
      intro x
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsq_lim : Tendsto (fun n ↦ ‖(ContinuousLinearMap.adjoint T ^ n) x‖ ^ 2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n ↦
            RCLike.re ⟪((ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint T) ^ n) ∘L
              (ContinuousLinearMap.adjoint T ^ n)) x, x⟫_ℂ)
            atTop (𝓝 (RCLike.re ⟪A' x, x⟫_ℂ)) :=
          (Complex.continuous_re.comp (Continuous.inner continuous_id continuous_const)).tendsto
            (A' x) |>.comp (hlimA' x)
        rw [hA'0, zero_apply, inner_zero_left, map_zero] at h1
        refine h1.congr fun n ↦ ?_
        have hadj : ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint T ^ n) =
            ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint T) ^ n := by
          rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint]
        change RCLike.re ⟪(ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint T) ^ n)
          ((ContinuousLinearMap.adjoint T ^ n) x), x⟫_ℂ =
            ‖(ContinuousLinearMap.adjoint T ^ n) x‖ ^ 2
        rw [← hadj, ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
        simp [← Complex.ofReal_pow]
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
    obtain ⟨M₀, hM₀_cl, hM₀_bot, hM₀_top, hM₀_inv⟩ :=
      exists_nontrivial_invariant_subspace_of_c0 hH hTadj_norm hdef_adj hc0' hNoMax
    have : CompleteSpace M₀ := hM₀_cl.completeSpace_coe
    refine ⟨M₀ᗮ, Submodule.isClosed_orthogonal M₀, ?_, ?_, ?_⟩
    · intro hbot
      have htop : M₀ = ⊤ := by
        rw [← Submodule.orthogonal_orthogonal M₀, hbot, Submodule.bot_orthogonal_eq_top]
      exact hM₀_top htop
    · intro htop
      have hbot : M₀ = ⊥ := by
        rw [← Submodule.orthogonal_orthogonal M₀, htop, Submodule.top_orthogonal_eq_bot]
      exact hM₀_bot hbot
    · intro x hx
      rw [Submodule.mem_orthogonal] at hx ⊢
      intro y hy
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact hx (ContinuousLinearMap.adjoint T y) (hM₀_inv y hy)
  -- Subcase 3d: A' ≠ 0 and ker A' ≠ ⊥.
  by_cases hkerA' : A'.ker ≠ ⊥
  · have : CompleteSpace A'.ker := A'.isClosed_ker.completeSpace_coe
    refine ⟨A'.kerᗮ, Submodule.isClosed_orthogonal A'.ker, ?_, ?_, ?_⟩
    · intro hbot
      have htop : A'.ker = ⊤ := by
        rw [← Submodule.orthogonal_orthogonal A'.ker, hbot, Submodule.bot_orthogonal_eq_top]
      apply hA'0
      ext x
      have hx : x ∈ A'.ker := htop ▸ Submodule.mem_top
      exact hx
    · intro htop
      have hbot : A'.ker = ⊥ := by
        rw [← Submodule.orthogonal_orthogonal A'.ker, htop, Submodule.top_orthogonal_eq_bot]
      exact hkerA' hbot
    · intro x hx
      rw [Submodule.mem_orthogonal] at hx ⊢
      intro y hy
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact hx (ContinuousLinearMap.adjoint T y) (hkerA'_inv y hy)
  -- Subcase 3e (C_{11} case): ker A = ⊥ and ker A' = ⊥.
  push Not at hkerA hkerA'
  let X : H →L[ℂ] H := CFC.sqrt A
  let Y : H →L[ℂ] H := CFC.sqrt A'
  have hX_inj : Function.Injective X :=
    LinearMap.ker_eq_bot.mp (by change X.ker = ⊥; rw [ker_cfc_sqrt h0A, hkerA])
  have hY_inj : Function.Injective Y :=
    LinearMap.ker_eq_bot.mp (by change Y.ker = ⊥; rw [ker_cfc_sqrt h0A', hkerA'])
  have hX_dense : Dense (Set.range X) := by
    have htop : X.range.topologicalClosure = ⊤ := by
      rw [topologicalClosure_range_cfc_sqrt h0A, hkerA, Submodule.bot_orthogonal_eq_top]
    rw [dense_iff_closure_eq]
    have hset : (X.range : Set H) = Set.range X := by ext y; simp
    rw [← hset, ← Submodule.topologicalClosure_coe, htop, Submodule.top_coe]
  have hY_dense : Dense (Set.range Y) := by
    have htop : Y.range.topologicalClosure = ⊤ := by
      rw [topologicalClosure_range_cfc_sqrt h0A', hkerA', Submodule.bot_orthogonal_eq_top]
    rw [dense_iff_closure_eq]
    have hset : (Y.range : Set H) = Set.range Y := by ext y; simp
    rw [← hset, ← Submodule.topologicalClosure_coe, htop, Submodule.top_coe]
  have hX_norm : ∀ x : H, ‖X (T x)‖ = ‖X x‖ := by
    intro x
    have hsq : ‖X (T x)‖ ^ 2 = ‖X x‖ ^ 2 := by
      rw [norm_cfc_sqrt_apply_sq h0A, norm_cfc_sqrt_apply_sq h0A,
        ← ContinuousLinearMap.adjoint_inner_left]
      have htx : ContinuousLinearMap.adjoint T (A (T x)) = A x :=
        congrArg (fun S : H →L[ℂ] H ↦ S x) hTAT
      rw [htx]
    nlinarith [norm_nonneg (X (T x)), norm_nonneg (X x)]
  have hY_norm : ∀ x : H, ‖Y (ContinuousLinearMap.adjoint T x)‖ = ‖Y x‖ := by
    intro x
    have hsq : ‖Y (ContinuousLinearMap.adjoint T x)‖ ^ 2 = ‖Y x‖ ^ 2 := by
      rw [norm_cfc_sqrt_apply_sq h0A', norm_cfc_sqrt_apply_sq h0A',
        ← ContinuousLinearMap.adjoint_inner_left]
      have htx : ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint T)
          (A' (ContinuousLinearMap.adjoint T x)) = A' x :=
        congrArg (fun S : H →L[ℂ] H ↦ S x) hT'A'T'
      rw [htx]
    nlinarith [norm_nonneg (Y (ContinuousLinearMap.adjoint T x)), norm_nonneg (Y x)]
  have hTadj_surj : Function.Surjective (ContinuousLinearMap.adjoint T) := by
    let e : H ≃L[ℂ] H := equivOfBijective hbij
    intro y
    refine ⟨ContinuousLinearMap.adjoint (e.symm : H →L[ℂ] H) y, ?_⟩
    have hcomp : ContinuousLinearMap.adjoint T ∘L
        ContinuousLinearMap.adjoint (e.symm : H →L[ℂ] H) = 1 := by
      rw [← ContinuousLinearMap.adjoint_comp]
      have he : (e.symm : H →L[ℂ] H) ∘L T = 1 := by
        ext x
        change e.symm (e x) = x
        exact e.symm_apply_apply x
      rw [he, adjoint_one_eq]
    exact congrArg (fun S : H →L[ℂ] H ↦ S y) hcomp
  obtain ⟨U, hUX, hU_adj_U, hU_U_adj⟩ :=
    exists_unitary_intertwine_of_dense_range hX_dense hbij.2 hX_norm
  obtain ⟨U', hU'Y, hU'_adj_U', hU'_U'_adj⟩ :=
    exists_unitary_intertwine_of_dense_range hY_dense hTadj_surj hY_norm
  let V : H →L[ℂ] H := ContinuousLinearMap.adjoint U'
  have hV_adj_V : ContinuousLinearMap.adjoint V ∘L V = 1 := by
    simpa [V] using hU'_U'_adj
  have hV_V_adj : V ∘L ContinuousLinearMap.adjoint V = 1 := by
    simpa [V] using hU'_adj_U'
  have hTY : T ∘L Y = Y ∘L V := by
    have h1 := congrArg ContinuousLinearMap.adjoint hU'Y
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      adjoint_cfc_sqrt, ContinuousLinearMap.adjoint_adjoint] at h1
    exact h1.symm
  let Z : H →L[ℂ] H := X ∘L Y
  have hZ_dense : Dense (Set.range Z) := by
    have h1 : DenseRange X := hX_dense
    have h2 : DenseRange Y := hY_dense
    exact h1.comp h2 X.continuous
  have hZV : Z ∘L V = U ∘L Z := by
    calc Z ∘L V = X ∘L (Y ∘L V) := ContinuousLinearMap.comp_assoc X Y V
      _ = X ∘L (T ∘L Y) := by rw [← hTY]
      _ = (X ∘L T) ∘L Y := (ContinuousLinearMap.comp_assoc X T Y).symm
      _ = (U ∘L X) ∘L Y := by rw [hUX]
      _ = U ∘L Z := ContinuousLinearMap.comp_assoc U X Y
  have hU_normal : IsStarNormal U := by
    refine ⟨?_⟩
    change ContinuousLinearMap.adjoint U ∘L U = U ∘L ContinuousLinearMap.adjoint U
    rw [hU_adj_U, hU_U_adj]
  have hV_normal : IsStarNormal V := by
    refine ⟨?_⟩
    change ContinuousLinearMap.adjoint V ∘L V = V ∘L ContinuousLinearMap.adjoint V
    rw [hV_adj_V, hV_V_adj]
  have hZV_star : Z ∘L star V = star U ∘L Z :=
    ContinuousLinearMap.comp_star_eq_star_comp_of_mul_star_self_of_star_mul_self
      Z hV_V_adj hU_adj_U hZV
  have hNontrivOp : Nontrivial (H →L[ℂ] H) := by
    refine ⟨⟨1, 0, ?_⟩⟩
    intro h10
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    exact hx (congrArg (fun S : H →L[ℂ] H ↦ S x) h10)
  have hspec_ne : (spectrum ℂ U).Nonempty := spectrum.nonempty U
  obtain ⟨μ₁, hμ₁⟩ := hspec_ne
  have hex_μ₂ : ∃ μ₂ ∈ spectrum ℂ U, μ₂ ≠ μ₁ := by
    by_contra hno
    push Not at hno
    have hU_scalar : U = μ₁ • (1 : H →L[ℂ] H) := by
      have hid : cfc (id : ℂ → ℂ) U = U := cfc_id' ℂ U
      have hconst : cfc (fun _ : ℂ ↦ μ₁) U = μ₁ • (1 : H →L[ℂ] H) := by
        rw [cfc_const μ₁ U, Algebra.algebraMap_eq_smul_one]
      rw [← hid, ← hconst]
      exact cfc_congr fun z hz ↦ hno z hz
    apply hscalar
    refine ⟨μ₁, ?_⟩
    ext x
    apply hX_inj
    have h1 : X (T x) = U (X x) := (congrArg (fun S : H →L[ℂ] H ↦ S x) hUX).symm
    rw [h1, hU_scalar]
    simp [map_smul]
  obtain ⟨μ₂, hμ₂, hμ₂₁⟩ := hex_μ₂
  let ε : ℝ := ‖μ₁ - μ₂‖ / 3
  have hε_pos : 0 < ε := by
    have hne : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr hμ₂₁.symm
    exact div_pos (norm_pos_iff.mpr hne) (by norm_num)
  let f : ℂ → ℂ := fun z ↦ ((max 0 (ε - ‖z - μ₁‖) : ℝ) : ℂ)
  let g : ℂ → ℂ := fun z ↦ ((max 0 (ε - ‖z - μ₂‖) : ℝ) : ℂ)
  have hf_cont : Continuous f := by fun_prop
  have hg_cont : Continuous g := by fun_prop
  have hf_μ₁ : f μ₁ ≠ 0 := by
    simp only [f, sub_self, norm_zero, sub_zero, max_eq_right hε_pos.le]
    exact Complex.ofReal_ne_zero.mpr hε_pos.ne'
  have hg_μ₂ : g μ₂ ≠ 0 := by
    simp only [g, sub_self, norm_zero, sub_zero, max_eq_right hε_pos.le]
    exact Complex.ofReal_ne_zero.mpr hε_pos.ne'
  have hgf_zero : ∀ z : ℂ, g z * f z = 0 := by
    intro z
    by_cases h1 : ε ≤ ‖z - μ₁‖
    · have hf0 : f z = 0 := by
        simp only [f, max_eq_left (sub_nonpos.mpr h1), Complex.ofReal_zero]
      rw [hf0, mul_zero]
    · push Not at h1
      have h2 : ε ≤ ‖z - μ₂‖ := by
        have htri : ‖μ₁ - μ₂‖ ≤ ‖z - μ₁‖ + ‖z - μ₂‖ := by
          have heq : μ₁ - μ₂ = -(z - μ₁) + (z - μ₂) := by ring
          calc ‖μ₁ - μ₂‖ = ‖-(z - μ₁) + (z - μ₂)‖ := congrArg norm heq
            _ ≤ ‖-(z - μ₁)‖ + ‖z - μ₂‖ := norm_add_le _ _
            _ = ‖z - μ₁‖ + ‖z - μ₂‖ := by rw [norm_neg]
        linarith [show ‖μ₁ - μ₂‖ = 3 * ε by simp only [ε]; ring]
      have hg0 : g z = 0 := by
        simp only [g, max_eq_left (sub_nonpos.mpr h2), Complex.ofReal_zero]
      rw [hg0, zero_mul]
  have hcfcfU_ne : cfc f U ≠ 0 := by
    intro h0
    have hmem : f μ₁ ∈ spectrum ℂ (cfc f U) := by
      rw [cfc_map_spectrum (R := ℂ) f U hU_normal hf_cont.continuousOn]
      exact ⟨μ₁, hμ₁, rfl⟩
    rw [h0, spectrum.zero_eq] at hmem
    exact hf_μ₁ hmem
  have hcfcgU_ne : cfc g U ≠ 0 := by
    intro h0
    have hmem : g μ₂ ∈ spectrum ℂ (cfc g U) := by
      rw [cfc_map_spectrum (R := ℂ) g U hU_normal hg_cont.continuousOn]
      exact ⟨μ₂, hμ₂, rfl⟩
    rw [h0, spectrum.zero_eq] at hmem
    exact hg_μ₂ hmem
  have hgf_cfc : cfc g U ∘L cfc f U = 0 := by
    change cfc g U * cfc f U = 0
    rw [← cfc_mul (R := ℂ) g f U hg_cont.continuousOn hf_cont.continuousOn]
    have hcongr : cfc (fun z ↦ g z * f z) U = cfc (fun _ : ℂ ↦ (0 : ℂ)) U :=
      cfc_congr fun z _ ↦ hgf_zero z
    rw [hcongr, cfc_const_zero]
  have hcgU_comm : cfc g U ∘L U = U ∘L cfc g U := by
    change cfc g U * U = U * cfc g U
    nth_rw 2 [← cfc_id' ℂ U]
    nth_rw 3 [← cfc_id' ℂ U]
    rw [← cfc_mul (R := ℂ) g (fun z ↦ z) U hg_cont.continuousOn continuous_id.continuousOn,
      ← cfc_mul (R := ℂ) (fun z ↦ z) g U continuous_id.continuousOn hg_cont.continuousOn]
    exact cfc_congr fun z _ ↦ mul_comm (g z) z
  have hZ_cfc : Z ∘L cfc f V = cfc f U ∘L Z :=
    ContinuousLinearMap.comp_cfc_eq_cfc_comp Z hZV hZV_star f
      hf_cont.continuousOn hf_cont.continuousOn
  let M : Submodule ℂ H := (cfc g U ∘L X).ker
  refine ⟨M, (cfc g U ∘L X).isClosed_ker, ?_, ?_, ?_⟩
  · intro hbot
    have hcfcfV_ne : cfc f V ≠ 0 := by
      intro h0
      have hZU0 : cfc f U ∘L Z = 0 := by
        rw [← hZ_cfc, h0, ContinuousLinearMap.comp_zero]
      apply hcfcfU_ne
      have hEq : (⇑(cfc f U) : H → H) = fun _ ↦ (0 : H) :=
        Continuous.ext_on hZ_dense (cfc f U).continuous continuous_const <| by
          rintro _ ⟨w, rfl⟩
          exact congrArg (fun S : H →L[ℂ] H ↦ S w) hZU0
      exact ContinuousLinearMap.ext fun y ↦ congrFun hEq y
    have hex_w : ∃ w : H, cfc f V w ≠ 0 := by
      by_contra hno
      push Not at hno
      exact hcfcfV_ne (ContinuousLinearMap.ext hno)
    obtain ⟨w, hw⟩ := hex_w
    let x : H := Y (cfc f V w)
    have hx_ne : x ≠ 0 := fun h0 ↦ hw (hY_inj (h0.trans (map_zero Y).symm))
    have hx_mem : x ∈ M := by
      change cfc g U (X (Y (cfc f V w))) = 0
      have h1 : X (Y (cfc f V w)) = (Z ∘L cfc f V) w := rfl
      rw [h1, hZ_cfc, ContinuousLinearMap.comp_apply]
      exact congrArg (fun S : H →L[ℂ] H ↦ S (Z w)) hgf_cfc
    rw [hbot, Submodule.mem_bot] at hx_mem
    exact hx_ne hx_mem
  · intro htop
    apply hcfcgU_ne
    have hEq : (⇑(cfc g U) : H → H) = fun _ ↦ (0 : H) :=
      Continuous.ext_on hX_dense (cfc g U).continuous continuous_const <| by
        rintro _ ⟨x, rfl⟩
        have hx : x ∈ M := htop ▸ Submodule.mem_top
        exact hx
    exact ContinuousLinearMap.ext fun y ↦ congrFun hEq y
  · intro x hx
    change cfc g U (X (T x)) = 0
    have h1 : X (T x) = U (X x) := (congrArg (fun S : H →L[ℂ] H ↦ S x) hUX).symm
    have h2 : cfc g U (U (X x)) = U (cfc g U (X x)) :=
      congrArg (fun S : H →L[ℂ] H ↦ S (X x)) hcgU_comm
    have hx0 : cfc g U (X x) = 0 := hx
    rw [h1, h2, hx0, map_zero]

end InvariantSubspace

end Papers.arxiv_2411_01933
