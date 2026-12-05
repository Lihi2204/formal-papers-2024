module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Luis Acosta Babb, "Exploring Convexity
   in Normed Spaces", arXiv:2405.13463, https://arxiv.org/abs/2405.13463. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2405_13463.Convexity

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.Analysis.Convex.Uniform.Rpow
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Convexity in Sequence and `L^p` Spaces

This module formalizes the remaining Section 1 examples, counterexamples, and `L^p` uniform
convexity theorems from Ryan L. Acosta Babb, *Exploring Convexity in Normed Spaces*
(`arXiv:2405.13463v1`).

## Main declarations

* `Papers.«arxiv-2405.13463».piLp_one_not_strictConvexSpace`,
  `Papers.«arxiv-2405.13463».piLp_one_not_uniformConvexSpace`: the Manhattan norm on
  `PiLp 1 (fun _ : Fin n ↦ ℝ)` fails strict and uniform convexity for `2 ≤ n`.
* `Papers.«arxiv-2405.13463».L1AddL2`, `Papers.«arxiv-2405.13463».L1AddL2.equivLpOne`,
  `Papers.«arxiv-2405.13463».strictConvexSpace_L1AddL2`,
  `Papers.«arxiv-2405.13463».L1AddL2.seqX`, `Papers.«arxiv-2405.13463».L1AddL2.seqY`,
  `Papers.«arxiv-2405.13463».not_uniformConvexSpace_L1AddL2`: the sequence space `ℓ¹` equipped with
  `‖x‖₁ + ‖x‖₂` is strictly convex but not uniformly convex.
* `Papers.«arxiv-2405.13463».lp_uniformConvexSpace`,
  `Papers.«arxiv-2405.13463».measureTheoryLp_uniformConvexSpace_real`,
  `Papers.«arxiv-2405.13463».measureTheoryLp_uniformConvexSpace_rclike`: `ℓ^p` and `L^p(μ)` are
  uniformly convex for `1 < p < ∞`.
* `Papers.«arxiv-2405.13463».exEllInftyX`, `Papers.«arxiv-2405.13463».exEllInftyY`,
  `Papers.«arxiv-2405.13463».lp_infty_not_strictConvexSpace`,
  `Papers.«arxiv-2405.13463».lp_infty_not_uniformConvexSpace`,
  `Papers.«arxiv-2405.13463».measureTheoryLp_one_volume_not_strictConvexSpace`,
  `Papers.«arxiv-2405.13463».measureTheoryLp_one_volume_not_uniformConvexSpace`,
  `Papers.«arxiv-2405.13463».measureTheoryLp_infty_volume_not_strictConvexSpace`,
  `Papers.«arxiv-2405.13463».measureTheoryLp_infty_volume_not_uniformConvexSpace`:
  counterexamples in `ℓ^∞`, `L¹(ℝ)`, and `L^∞(ℝ)`.

## Source correspondence

* Manhattan norm counterexample (`exploring_convexity.tex`, L174–180):
  `piLp_one_not_strictConvexSpace`, `piLp_one_not_uniformConvexSpace`.
* Example 7 (`exploring_convexity.tex`, L195–220): `L1AddL2`, `L1AddL2.equivLpOne`,
  `strictConvexSpace_L1AddL2`, `L1AddL2.seqX`, `L1AddL2.seqY`, `not_uniformConvexSpace_L1AddL2`.
* Theorem 8 (`exploring_convexity.tex`, L224–229): `lp_uniformConvexSpace`,
  `measureTheoryLp_uniformConvexSpace_real`, `measureTheoryLp_uniformConvexSpace_rclike`.
* Example 9 (`\label{ex:ellinfty}`, L231–240): `exEllInftyX`, `exEllInftyY`,
  `lp_infty_not_strictConvexSpace`, `lp_infty_not_uniformConvexSpace`,
  `measureTheoryLp_one_volume_not_strictConvexSpace`,
  `measureTheoryLp_one_volume_not_uniformConvexSpace`,
  `measureTheoryLp_infty_volume_not_strictConvexSpace`,
  `measureTheoryLp_infty_volume_not_uniformConvexSpace`.
-/

@[expose] public section

namespace Papers.arxiv_2405_13463

open MeasureTheory
open scoped ENNReal NNReal Real lp

section ManhattanNorm

/-- For `2 ≤ n`, `ℝⁿ` equipped with the `ℓ¹` (Manhattan) norm `PiLp 1 (fun _ : Fin n ↦ ℝ)` is not
strictly convex. -/
theorem piLp_one_not_strictConvexSpace {n : ℕ} (hn : 2 ≤ n) :
    ¬ StrictConvexSpace ℝ (PiLp 1 (fun _ : Fin n ↦ ℝ)) := by
  intro hSC
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  let x : PiLp 1 (fun _ : Fin n ↦ ℝ) := PiLp.single 1 i₀ 1
  let y : PiLp 1 (fun _ : Fin n ↦ ℝ) := PiLp.single 1 i₁ 1
  have hx : ‖x‖ = 1 := by simp [x]
  have hy : ‖y‖ = 1 := by simp [y]
  have hxy : x ≠ y := by
    intro heq
    have h0 := congr_fun (congr_arg WithLp.ofLp heq) i₀
    simp [x, y, hi01] at h0
  have hsum : ‖x + y‖ = 2 := by
    rw [PiLp.norm_eq_sum (by norm_num)]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, PiLp.add_apply,
      PiLp.single_apply, x, y]
    have hpt : ∀ i : Fin n, ‖(if i = i₀ then (1 : ℝ) else 0) +
        (if i = i₁ then (1 : ℝ) else 0)‖ =
        (if i = i₀ then (1 : ℝ) else 0) + (if i = i₁ then (1 : ℝ) else 0) := by
      intro i
      split_ifs <;> norm_num
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num
  have hmid : ‖(1 / 2 : ℝ) • (x + y)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hsum]
    norm_num
  exact hxy ((strictConvexSpace_iff_midpoint_sphere.1 hSC) hx hy hmid)

/-- For `2 ≤ n`, `ℝⁿ` equipped with the `ℓ¹` (Manhattan) norm `PiLp 1 (fun _ : Fin n ↦ ℝ)` is not
uniformly convex. -/
theorem piLp_one_not_uniformConvexSpace {n : ℕ} (hn : 2 ≤ n) :
    ¬ UniformConvexSpace (PiLp 1 (fun _ : Fin n ↦ ℝ)) := fun _ ↦
  piLp_one_not_strictConvexSpace hn strictConvexSpace_of_uniformConvexSpace

end ManhattanNorm

section L1AddL2Example

/-- The sequence space `ℓ¹(ℕ, ℝ)` equipped with the norm `‖x‖₁ + ‖x‖₂`. -/
@[ext]
structure L1AddL2 where
  /-- Underlying `ℓ¹` sequence. -/
  toLp : ℓ¹(ℕ, ℝ)

namespace L1AddL2

/-- Coercion of `L1AddL2` to `ℕ → ℝ` via the underlying `ℓ¹` sequence. -/
instance : CoeFun L1AddL2 (fun _ ↦ ℕ → ℝ) where
  coe x := ⇑x.toLp

@[simp]
theorem coeFn_mk (x : ℓ¹(ℕ, ℝ)) : ⇑(mk x) = ⇑x := rfl

/-- Zero element of `L1AddL2`. -/
noncomputable instance : Zero L1AddL2 := ⟨⟨0⟩⟩
/-- Addition on `L1AddL2`, inherited from `ℓ¹(ℕ, ℝ)`. -/
noncomputable instance : Add L1AddL2 := ⟨fun x y ↦ ⟨x.toLp + y.toLp⟩⟩
/-- Negation on `L1AddL2`, inherited from `ℓ¹(ℕ, ℝ)`. -/
noncomputable instance : Neg L1AddL2 := ⟨fun x ↦ ⟨-x.toLp⟩⟩
/-- Subtraction on `L1AddL2`, inherited from `ℓ¹(ℕ, ℝ)`. -/
noncomputable instance : Sub L1AddL2 := ⟨fun x y ↦ ⟨x.toLp - y.toLp⟩⟩
/-- Natural scalar multiplication on `L1AddL2`. -/
noncomputable instance : SMul ℕ L1AddL2 := ⟨fun n x ↦ ⟨n • x.toLp⟩⟩
/-- Integer scalar multiplication on `L1AddL2`. -/
noncomputable instance : SMul ℤ L1AddL2 := ⟨fun n x ↦ ⟨n • x.toLp⟩⟩
/-- Real scalar multiplication on `L1AddL2`. -/
noncomputable instance : SMul ℝ L1AddL2 := ⟨fun c x ↦ ⟨c • x.toLp⟩⟩

@[simp] theorem toLp_zero : (0 : L1AddL2).toLp = 0 := rfl
@[simp] theorem toLp_add (x y : L1AddL2) : (x + y).toLp = x.toLp + y.toLp := rfl
@[simp] theorem toLp_neg (x : L1AddL2) : (-x).toLp = -x.toLp := rfl
@[simp] theorem toLp_sub (x y : L1AddL2) : (x - y).toLp = x.toLp - y.toLp := rfl
@[simp] theorem toLp_smul (c : ℝ) (x : L1AddL2) : (c • x).toLp = c • x.toLp := rfl

@[simp] theorem zero_apply (k : ℕ) : (0 : L1AddL2) k = 0 := rfl
@[simp] theorem add_apply (x y : L1AddL2) (k : ℕ) : (x + y) k = x k + y k := rfl
@[simp] theorem neg_apply (x : L1AddL2) (k : ℕ) : (-x) k = -x k := rfl
@[simp] theorem sub_apply (x y : L1AddL2) (k : ℕ) : (x - y) k = x k - y k := rfl
@[simp] theorem smul_apply (c : ℝ) (x : L1AddL2) (k : ℕ) : (c • x) k = c * x k := rfl

/-- Additive commutative group structure on `L1AddL2`. -/
noncomputable instance : AddCommGroup L1AddL2 :=
  Function.Injective.addCommGroup toLp (fun _ _ h ↦ L1AddL2.ext h) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `L1AddL2`. -/
noncomputable instance : Module ℝ L1AddL2 :=
  Function.Injective.module ℝ
    { toFun := toLp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ L1AddL2.ext h) (fun _ _ ↦ rfl)

/-- Canonical inclusion of `L1AddL2` into `ℓ²(ℕ, ℝ)` as a real linear map. -/
noncomputable def toL2 : L1AddL2 →ₗ[ℝ] ℓ²(ℕ, ℝ) where
  toFun x := lp.linearMapOfLE ℝ (fun _ : ℕ ↦ ℝ) (by norm_num : (1 : ℝ≥0∞) ≤ 2) x.toLp
  map_add' x y := by ext k; rfl
  map_smul' c x := by ext k; rfl

@[simp]
theorem toL2_apply (x : L1AddL2) (k : ℕ) : x.toL2 k = x k := rfl

/-- The canonical inclusion `toL2 : L1AddL2 →ₗ[ℝ] ℓ²(ℕ, ℝ)` is injective. -/
theorem toL2_injective : Function.Injective toL2 := by
  intro x y h
  ext k
  exact congr_fun (congr_arg (fun z : ℓ²(ℕ, ℝ) ↦ (z : ℕ → ℝ)) h) k

/-- Normed additive commutative group structure on `L1AddL2` with norm `‖x‖₁ + ‖x‖₂`. -/
noncomputable instance : NormedAddCommGroup L1AddL2 :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x ↦ ‖x.toLp‖ + ‖x.toL2‖
      map_zero' := by simp
      neg' := fun x ↦ by simp
      add_le' := fun x y ↦ by
        rw [toLp_add, map_add]
        exact (add_le_add (norm_add_le x.toLp y.toLp) (norm_add_le x.toL2 y.toL2)).trans_eq
          (by ring)
      eq_zero_of_map_eq_zero' := fun x hx ↦ by
        have h1 : ‖x.toLp‖ = 0 := by linarith [norm_nonneg x.toLp, norm_nonneg x.toL2]
        exact L1AddL2.ext (norm_eq_zero.1 h1) }

/-- Unfolding formula for the norm on `L1AddL2`. -/
theorem norm_def (x : L1AddL2) : ‖x‖ = ‖x.toLp‖ + ‖x.toL2‖ := rfl

/-- Real normed space structure on `L1AddL2`. -/
noncomputable instance : NormedSpace ℝ L1AddL2 where
  norm_smul_le c x := by
    rw [norm_def, toLp_smul, map_smul, norm_smul, norm_smul, norm_def]
    linarith

/-- The `ℓ²` norm of a sequence in `L1AddL2` is bounded above by its `ℓ¹` norm. -/
theorem norm_toL2_le_norm_toLp (x : L1AddL2) : ‖x.toL2‖ ≤ ‖x.toLp‖ := by
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) zero_lt_two,
    Real.rpow_two, Real.rpow_two]
  have hsum2 : HasSum (fun k : ℕ ↦ ‖x k‖ ^ (2 : ℝ)) (‖x.toL2‖ ^ (2 : ℝ)) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) x.toL2
  have hsum1 : HasSum (fun k : ℕ ↦ ‖x k‖) ‖x.toLp‖ := by
    simpa [Real.rpow_one] using lp.hasSum_norm (p := 1) (by norm_num) x.toLp
  have hbd : HasSum (fun k : ℕ ↦ ‖x.toLp‖ * ‖x k‖) (‖x.toLp‖ * ‖x.toLp‖) :=
    hsum1.mul_left ‖x.toLp‖
  calc
    ‖x.toL2‖ ^ 2 = ‖x.toL2‖ ^ (2 : ℝ) := (Real.rpow_two _).symm
    _ ≤ ‖x.toLp‖ * ‖x.toLp‖ := by
      refine hasSum_le (fun k ↦ ?_) hsum2 hbd
      rw [Real.rpow_two, sq]
      exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm one_ne_zero x.toLp k)
        (norm_nonneg _)
    _ = ‖x.toLp‖ ^ 2 := (sq _).symm

/-- The `ℓ¹` norm is bounded above by the `L1AddL2` norm. -/
theorem norm_toLp_le_norm (x : L1AddL2) : ‖x.toLp‖ ≤ ‖x‖ := by
  rw [norm_def]
  linarith [norm_nonneg x.toL2]

/-- The `L1AddL2` norm is bounded above by twice the `ℓ¹` norm. -/
theorem norm_le_two_mul_norm_toLp (x : L1AddL2) : ‖x‖ ≤ 2 * ‖x.toLp‖ := by
  rw [norm_def]
  linarith [norm_toL2_le_norm_toLp x]

/-- Continuous linear equivalence between `L1AddL2` and `ℓ¹(ℕ, ℝ)`. -/
noncomputable def equivLpOne : L1AddL2 ≃L[ℝ] ℓ¹(ℕ, ℝ) :=
  let e : L1AddL2 ≃ₗ[ℝ] ℓ¹(ℕ, ℝ) :=
    { toFun := toLp
      invFun := mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  LinearEquiv.toContinuousLinearEquivOfBounds e 1 2
    (fun x ↦ by simpa [e] using norm_toLp_le_norm x)
    (fun x ↦ by simpa [e] using norm_le_two_mul_norm_toLp (mk x))

@[simp]
theorem equivLpOne_apply (x : L1AddL2) : equivLpOne x = x.toLp := rfl

@[simp]
theorem equivLpOne_symm_apply (x : ℓ¹(ℕ, ℝ)) : equivLpOne.symm x = mk x := rfl

/-- `L1AddL2` is a complete normed space (Banach space), since it is linearly homeomorphic to
`ℓ¹(ℕ, ℝ)`. -/
noncomputable instance : CompleteSpace L1AddL2 :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
      ((equivLpOne : L1AddL2 →L[ℝ] ℓ¹(ℕ, ℝ)).uniformContinuous.comp_cauchySeq hu)
    refine ⟨equivLpOne.symm v, ?_⟩
    have hcomp := (equivLpOne.symm.continuous.continuousAt.tendsto.comp hv)
    simpa [Function.comp_def] using hcomp

end L1AddL2

/-- The sequence space `ℓ¹(ℕ, ℝ)` equipped with `‖x‖₁ + ‖x‖₂` is strictly convex. -/
theorem strictConvexSpace_L1AddL2 : StrictConvexSpace ℝ L1AddL2 := by
  refine StrictConvexSpace.of_norm_add_ne_two fun x y hx hy hxy hsum ↦ hxy ?_
  have _ : StrictConvexSpace ℝ ℓ²(ℕ, ℝ) :=
    strictConvexSpace_of_innerProductSpace ℝ ℓ²(ℕ, ℝ)
  have hnotray : ¬ SameRay ℝ x.toL2 y.toL2 := by
    intro hray
    rw [sameRay_iff_norm_smul_eq] at hray
    have hsmul : ‖x.toL2‖ • y = ‖y.toL2‖ • x :=
      L1AddL2.toL2_injective (by simpa only [map_smul] using hray)
    have hnorm_eq : ‖x.toL2‖ = ‖y.toL2‖ := by
      have h := congrArg norm hsmul
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg (norm_nonneg _), hx, hy, mul_one, mul_one] at h
      exact h
    have hx2_ne : ‖x.toL2‖ ≠ 0 := by
      intro h0
      have hx' : x = 0 := L1AddL2.toL2_injective (by simp [norm_eq_zero.1 h0])
      simp [hx'] at hx
    rw [← hnorm_eq] at hsmul
    exact hxy (smul_right_injective L1AddL2 hx2_ne hsmul).symm
  have hlt2 : ‖x.toL2 + y.toL2‖ < ‖x.toL2‖ + ‖y.toL2‖ :=
    norm_add_lt_of_not_sameRay hnotray
  have hle1 : ‖x.toLp + y.toLp‖ ≤ ‖x.toLp‖ + ‖y.toLp‖ := norm_add_le _ _
  have hlt : ‖x + y‖ < 2 := by
    rw [L1AddL2.norm_def, L1AddL2.toLp_add, map_add]
    have hxdef := L1AddL2.norm_def x
    have hydef := L1AddL2.norm_def y
    linarith
  exact absurd hsum hlt.ne

namespace L1AddL2

/-- First witness sequence `x_N` in `L1AddL2`: equal to `1` on `k < N` and `0` elsewhere. -/
noncomputable def seqX (N : ℕ) : L1AddL2 :=
  ⟨⟨fun k ↦ if k < N then 1 else 0, by
    refine (memℓp_zero ?_).of_exponent_ge zero_le
    refine (Finset.range N).finite_toSet.subset fun k hk ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_range, Set.mem_ofPred_eq, ne_eq] at hk ⊢
    by_contra hkN
    simp [hkN] at hk⟩⟩

/-- Second witness sequence `y_N` in `L1AddL2`: equal to `1` on `N ≤ k < 2 * N` and `0` elsewhere.
-/
noncomputable def seqY (N : ℕ) : L1AddL2 :=
  ⟨⟨fun k ↦ if N ≤ k ∧ k < 2 * N then 1 else 0, by
    refine (memℓp_zero ?_).of_exponent_ge zero_le
    refine (Finset.Ico N (2 * N)).finite_toSet.subset fun k hk ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_Ico, Set.mem_ofPred_eq, ne_eq] at hk ⊢
    by_contra hkN
    simp [hkN] at hk⟩⟩

@[simp]
theorem seqX_apply (N k : ℕ) : seqX N k = if k < N then 1 else 0 := rfl

@[simp]
theorem seqY_apply (N k : ℕ) : seqY N k = if N ≤ k ∧ k < 2 * N then 1 else 0 := rfl

private theorem norm_lp_indicator_finset {p : ℝ≥0∞} (hp : 0 < p.toReal) (s : Finset ℕ)
    (x : ℓ^p(ℕ, ℝ)) (hx : ∀ k, x k = if k ∈ s then 1 else 0) :
    ‖x‖ = (s.card : ℝ) ^ (1 / p.toReal) := by
  rw [lp.norm_eq_tsum_rpow hp]
  congr 1
  have hsum : HasSum (fun k : ℕ ↦ ‖x k‖ ^ p.toReal) (s.card : ℝ) := by
    have hpt : (fun k : ℕ ↦ ‖x k‖ ^ p.toReal) = fun k ↦ if k ∈ s then (1 : ℝ) else 0 := by
      ext k
      rw [hx k]
      split_ifs <;> simp [Real.zero_rpow hp.ne']
    rw [hpt]
    simpa using hasSum_sum_of_ne_finset_zero (s := s)
      (f := fun k ↦ if k ∈ s then (1 : ℝ) else 0) (fun k hk ↦ by simp [hk])
  exact hsum.tsum_eq

/-- Norm of the first witness sequence `seqX N` in `L1AddL2`. -/
theorem norm_seqX (N : ℕ) : ‖seqX N‖ = N + √N := by
  have h1 : ‖(seqX N).toLp‖ = N := by
    simpa using norm_lp_indicator_finset (p := 1) (by norm_num) (Finset.range N) (seqX N).toLp
      fun k ↦ by simp
  have h2 : ‖(seqX N).toL2‖ = √N := by
    have h := norm_lp_indicator_finset (p := 2) (by norm_num) (Finset.range N) (seqX N).toL2
      fun k ↦ by simp
    simpa [Real.sqrt_eq_rpow] using h
  rw [norm_def, h1, h2]

/-- Norm of the second witness sequence `seqY N` in `L1AddL2`. -/
theorem norm_seqY (N : ℕ) : ‖seqY N‖ = N + √N := by
  have hcard : (Finset.Ico N (2 * N)).card = N := by
    rw [Nat.card_Ico]
    omega
  have h1 : ‖(seqY N).toLp‖ = N := by
    have h := norm_lp_indicator_finset (p := 1) (by norm_num) (Finset.Ico N (2 * N))
      (seqY N).toLp fun k ↦ by simp
    simpa [hcard] using h
  have h2 : ‖(seqY N).toL2‖ = √N := by
    have h := norm_lp_indicator_finset (p := 2) (by norm_num) (Finset.Ico N (2 * N))
      (seqY N).toL2 fun k ↦ by simp
    simpa [hcard, Real.sqrt_eq_rpow] using h
  rw [norm_def, h1, h2]

/-- Norm of `seqX N + seqY N` in `L1AddL2`. -/
theorem norm_seqX_add_seqY (N : ℕ) : ‖seqX N + seqY N‖ = 2 * N + √(2 * N) := by
  have h1 : ‖(seqX N + seqY N).toLp‖ = 2 * N := by
    have h := norm_lp_indicator_finset (p := 1) (by norm_num) (Finset.range (2 * N))
      (seqX N + seqY N).toLp fun k ↦ by
        simp only [toLp_add, lp.coeFn_add, Pi.add_apply, Finset.mem_range]
        change seqX N k + seqY N k = if k < 2 * N then 1 else 0
        rw [seqX_apply, seqY_apply]
        by_cases hk1 : k < N <;> by_cases hk2 : k < 2 * N <;> simp [hk1, hk2]
        omega
    simpa [Nat.cast_mul, Nat.cast_ofNat] using h
  have h2 : ‖(seqX N + seqY N).toL2‖ = √(2 * N) := by
    have h := norm_lp_indicator_finset (p := 2) (by norm_num) (Finset.range (2 * N))
      (seqX N + seqY N).toL2 fun k ↦ by
        simp only [map_add, lp.coeFn_add, Pi.add_apply, toL2_apply, Finset.mem_range]
        rw [seqX_apply, seqY_apply]
        by_cases hk1 : k < N <;> by_cases hk2 : k < 2 * N <;> simp [hk1, hk2]
        omega
    simpa [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_eq_rpow] using h
  rw [norm_def, h1, h2]

private theorem norm_lp_abs_indicator_finset {p : ℝ≥0∞} (hp : 0 < p.toReal) (s : Finset ℕ)
    (x : ℓ^p(ℕ, ℝ)) (hx : ∀ k, ‖x k‖ = if k ∈ s then 1 else 0) :
    ‖x‖ = (s.card : ℝ) ^ (1 / p.toReal) := by
  rw [lp.norm_eq_tsum_rpow hp]
  congr 1
  have hsum : HasSum (fun k : ℕ ↦ ‖x k‖ ^ p.toReal) (s.card : ℝ) := by
    have hpt : (fun k : ℕ ↦ ‖x k‖ ^ p.toReal) = fun k ↦ if k ∈ s then (1 : ℝ) else 0 := by
      ext k
      rw [hx k]
      split_ifs <;> simp [Real.zero_rpow hp.ne']
    rw [hpt]
    simpa using hasSum_sum_of_ne_finset_zero (s := s)
      (f := fun k ↦ if k ∈ s then (1 : ℝ) else 0) (fun k hk ↦ by simp [hk])
  exact hsum.tsum_eq

/-- Norm of `seqX N - seqY N` in `L1AddL2`. -/
theorem norm_seqX_sub_seqY (N : ℕ) : ‖seqX N - seqY N‖ = 2 * N + √(2 * N) := by
  have h1 : ‖(seqX N - seqY N).toLp‖ = 2 * N := by
    have heq := norm_lp_abs_indicator_finset (p := 1) (by norm_num) (Finset.range (2 * N))
      (seqX N - seqY N).toLp fun k ↦ by
        simp only [toLp_sub, lp.coeFn_sub, Pi.sub_apply, Finset.mem_range]
        change ‖seqX N k - seqY N k‖ = if k < 2 * N then 1 else 0
        rw [seqX_apply, seqY_apply]
        by_cases hk1 : k < N <;> by_cases hk2 : k < 2 * N
        · simp [hk1, hk2, not_le.mpr hk1]
        · exfalso; omega
        · have hle : N ≤ k := Nat.le_of_not_lt hk1
          simp [hk1, hk2, hle]
        · simp [hk1, hk2]
    simpa [Nat.cast_mul, Nat.cast_ofNat] using heq
  have h2 : ‖(seqX N - seqY N).toL2‖ = √(2 * N) := by
    have heq := norm_lp_abs_indicator_finset (p := 2) (by norm_num) (Finset.range (2 * N))
      (seqX N - seqY N).toL2 fun k ↦ by
        simp only [map_sub, lp.coeFn_sub, Pi.sub_apply, toL2_apply, Finset.mem_range]
        rw [seqX_apply, seqY_apply]
        by_cases hk1 : k < N <;> by_cases hk2 : k < 2 * N
        · simp [hk1, hk2, not_le.mpr hk1]
        · exfalso; omega
        · have hle : N ≤ k := Nat.le_of_not_lt hk1
          simp [hk1, hk2, hle]
        · simp [hk1, hk2]
    simpa [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_eq_rpow] using heq
  rw [norm_def, h1, h2]

/-- Midpoint norm `‖(1 / 2 : ℝ) • (seqX N + seqY N)‖` in `L1AddL2`. -/
theorem norm_midpoint_seqX_seqY (N : ℕ) :
    ‖(1 / 2 : ℝ) • (seqX N + seqY N)‖ = N + √(2 * N) / 2 := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_seqX_add_seqY]
  ring

end L1AddL2

/-- The sequence space `ℓ¹(ℕ, ℝ)` equipped with `‖x‖₁ + ‖x‖₂` is not uniformly convex. -/
theorem not_uniformConvexSpace_L1AddL2 : ¬ UniformConvexSpace L1AddL2 := by
  intro hUC
  obtain ⟨δ, hδ0, hδ1, hball⟩ :=
    uniformConvexSpace_iff_closedBall.1 hUC (ε := 1) one_pos (by norm_num)
  have h1md : 0 < 1 - δ := sub_pos.2 hδ1
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - δ) ^ 2)
  have hNpos : 0 < N := by
    by_contra! hN0
    have h0 : (N : ℝ) = 0 := by
      have hle0 := Nat.le_zero.1 hN0
      simp [hle0]
    have hpos : (0 : ℝ) < 1 / (1 - δ) ^ 2 := by positivity
    linarith
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.2 hNpos
  set r : ℝ := (N : ℝ) + √(N : ℝ)
  have hrpos : 0 < r := by positivity
  set x : L1AddL2 := r⁻¹ • L1AddL2.seqX N
  set y : L1AddL2 := r⁻¹ • L1AddL2.seqY N
  have hx1 : ‖x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hrpos.le), L1AddL2.norm_seqX]
    exact inv_mul_cancel₀ hrpos.ne'
  have hy1 : ‖y‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hrpos.le), L1AddL2.norm_seqY]
    exact inv_mul_cancel₀ hrpos.ne'
  have hsep : (1 : ℝ) < ‖x - y‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hrpos.le),
      L1AddL2.norm_seqX_sub_seqY, inv_mul_eq_div, one_lt_div hrpos]
    have hsqrt_le : √(N : ℝ) < √(2 * (N : ℝ)) :=
      Real.sqrt_lt_sqrt hNreal.le (by linarith)
    dsimp [r]
    nlinarith
  have hxB : x ∈ Metric.closedBall (0 : L1AddL2) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, hx1]
  have hyB : y ∈ Metric.closedBall (0 : L1AddL2) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, hy1]
  have hmid := hball hxB hyB hsep
  rw [← smul_add, smul_comm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hrpos.le),
    L1AddL2.norm_midpoint_seqX_seqY, inv_mul_eq_div, div_lt_iff₀ hrpos] at hmid
  have hsqrt_bnd : √(N : ℝ) * (1 - δ) > 1 := by
    have h1 : 1 / (1 - δ) ^ 2 < N := hN
    have hsq : (1 / (1 - δ)) ^ 2 < N := by
      simpa [div_pow] using h1
    have hlt : 1 / (1 - δ) < √N := (Real.lt_sqrt (by positivity)).2 hsq
    rwa [div_lt_iff₀ h1md] at hlt
  have hsqrt2 : (0 : ℝ) ≤ √(2 * (N : ℝ)) := Real.sqrt_nonneg _
  have hNsq : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt hNreal.le
  dsimp [r] at hmid
  nlinarith

end L1AddL2Example

section LpUniformConvex

/-- The sequence space `lp E p` is uniformly convex for `1 < p < ∞` whenever the target space
`E` is a uniformly convex real normed space. -/
theorem lp_uniformConvexSpace {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    UniformConvexSpace (ℓ^p(α, E)) := by
  refine ⟨fun ε hε ↦ ?_⟩
  have hq : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  set q := p.toReal
  have hq0 : 0 < q := by linarith
  have hεq : 0 < ε ^ q := Real.rpow_pos_of_pos hε q
  obtain ⟨δ, hδ, hpt⟩ := TauCeti.exists_forall_norm_add_rpow_add_mul_norm_sub_rpow_le (E := E)
    hq (div_pos hεq four_pos)
  set A := max (2 ^ q - δ * ε ^ q / 2) 0
  have hA : A < 2 ^ q := max_lt (by linarith [mul_pos hδ hεq]) (by positivity)
  have hroot : A ^ q⁻¹ < 2 := by
    calc
      A ^ q⁻¹ < ((2 : ℝ) ^ q) ^ q⁻¹ :=
        Real.rpow_lt_rpow (le_max_right _ _) hA (inv_pos.2 hq0)
      _ = 2 := Real.rpow_rpow_inv zero_le_two hq0.ne'
  refine ⟨2 - A ^ q⁻¹, sub_pos.2 hroot, fun f hf g hg hfg ↦ ?_⟩
  rw [sub_sub_cancel]
  have hf_sum := lp.hasSum_norm hq0 f
  have hg_sum := lp.hasSum_norm hq0 g
  have hadd_sum := lp.hasSum_norm hq0 (f + g)
  have hsub_sum := lp.hasSum_norm hq0 (f - g)
  have hLHS : HasSum (fun i : α ↦ ‖(f + g) i‖ ^ q + δ * ‖(f - g) i‖ ^ q)
      (‖f + g‖ ^ q + δ * ‖f - g‖ ^ q) :=
    hadd_sum.add (hsub_sum.mul_left δ)
  have hRHS : HasSum (fun i : α ↦ (2 ^ (q - 1) + δ * (ε ^ q / 4)) * (‖f i‖ ^ q + ‖g i‖ ^ q))
      ((2 ^ (q - 1) + δ * (ε ^ q / 4)) * (‖f‖ ^ q + ‖g‖ ^ q)) :=
    (hf_sum.add hg_sum).mul_left _
  have hineq : ‖f + g‖ ^ q + δ * ‖f - g‖ ^ q ≤
      (2 ^ (q - 1) + δ * (ε ^ q / 4)) * (‖f‖ ^ q + ‖g‖ ^ q) :=
    hasSum_le (fun i ↦ hpt (f i) (g i)) hLHS hRHS
  rw [hf, hg, Real.one_rpow] at hineq
  have hsub : ε ^ q ≤ ‖f - g‖ ^ q := Real.rpow_le_rpow hε.le hfg hq0.le
  have h2 : (2 : ℝ) ^ (q - 1) * (1 + 1) = 2 ^ q := by
    rw [Real.rpow_sub_one two_ne_zero]
    ring
  have hadd : ‖f + g‖ ^ q ≤ A := le_max_of_le_left (by nlinarith)
  calc
    ‖f + g‖ = (‖f + g‖ ^ q) ^ q⁻¹ := (Real.rpow_rpow_inv (norm_nonneg _) hq0.ne').symm
    _ ≤ A ^ q⁻¹ := Real.rpow_le_rpow (by positivity) hadd (inv_nonneg.2 hq0.le)

/-- For `1 < p < ∞`, `Lp ℝ p μ` is uniformly convex for any measure `μ`. -/
theorem measureTheoryLp_uniformConvexSpace_real {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    UniformConvexSpace (Lp ℝ p μ) :=
  MeasureTheory.Lp.uniformConvexSpace (E := ℝ) (μ := μ) hp hp_top

/-- For `1 < p < ∞`, `Lp 𝕜 p μ` (`𝕜 = ℝ` or `ℂ`) is uniformly convex for any measure `μ`. -/
theorem measureTheoryLp_uniformConvexSpace_rclike {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α]
    (μ : Measure α) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    UniformConvexSpace (Lp 𝕜 p μ) := by
  let : NormedSpace ℝ 𝕜 := NormedSpace.restrictScalars ℝ 𝕜 𝕜
  have _ : UniformConvexSpace 𝕜 :=
    uniformConvexSpace_of_innerProductSpace 𝕜 𝕜
  exact MeasureTheory.Lp.uniformConvexSpace (E := 𝕜) (μ := μ) hp hp_top

end LpUniformConvex

section EndpointCounterexamples

/-- First witness element `(1, 1, 0, ...)` in `ℓ^∞(ℕ, ℝ)`. -/
noncomputable def exEllInftyX : ℓ^∞(ℕ, ℝ) :=
  ⟨fun k ↦ if k < 2 then 1 else 0, by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    split_ifs <;> norm_num⟩

/-- Second witness element `(0, 1, 1, 0, ...)` in `ℓ^∞(ℕ, ℝ)`. -/
noncomputable def exEllInftyY : ℓ^∞(ℕ, ℝ) :=
  ⟨fun k ↦ if 1 ≤ k ∧ k < 3 then 1 else 0, by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    split_ifs <;> norm_num⟩

@[simp]
theorem exEllInftyX_apply (k : ℕ) : exEllInftyX k = if k < 2 then 1 else 0 := rfl

@[simp]
theorem exEllInftyY_apply (k : ℕ) : exEllInftyY k = if 1 ≤ k ∧ k < 3 then 1 else 0 := rfl

/-- Norm of `exEllInftyX` in `ℓ^∞(ℕ, ℝ)` equals `1`. -/
theorem norm_exEllInftyX : ‖exEllInftyX‖ = 1 := by
  refine le_antisymm (lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_) ?_
  · rw [exEllInftyX_apply]
    split_ifs <;> norm_num
  · calc
      (1 : ℝ) = ‖exEllInftyX 0‖ := by simp [exEllInftyX_apply]
      _ ≤ ‖exEllInftyX‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ 0

/-- Norm of `exEllInftyY` in `ℓ^∞(ℕ, ℝ)` equals `1`. -/
theorem norm_exEllInftyY : ‖exEllInftyY‖ = 1 := by
  refine le_antisymm (lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_) ?_
  · rw [exEllInftyY_apply]
    split_ifs <;> norm_num
  · calc
      (1 : ℝ) = ‖exEllInftyY 1‖ := by simp [exEllInftyY_apply]
      _ ≤ ‖exEllInftyY‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ 1

/-- Norm of `exEllInftyX + exEllInftyY` in `ℓ^∞(ℕ, ℝ)` equals `2`. -/
theorem norm_exEllInftyX_add_exEllInftyY : ‖exEllInftyX + exEllInftyY‖ = 2 := by
  refine le_antisymm ?_ ?_
  · calc
      ‖exEllInftyX + exEllInftyY‖ ≤ ‖exEllInftyX‖ + ‖exEllInftyY‖ := norm_add_le _ _
      _ = 2 := by rw [norm_exEllInftyX, norm_exEllInftyY]; norm_num
  · calc
      (2 : ℝ) = ‖(exEllInftyX + exEllInftyY) 1‖ := by
        simp [exEllInftyX_apply, exEllInftyY_apply]
        norm_num
      _ ≤ ‖exEllInftyX + exEllInftyY‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ 1

/-- `ℓ^∞(ℕ, ℝ)` is not strictly convex. -/
theorem lp_infty_not_strictConvexSpace : ¬ StrictConvexSpace ℝ ℓ^∞(ℕ, ℝ) := by
  intro hSC
  have hne : exEllInftyX ≠ exEllInftyY := by
    intro heq
    have h0 := congr_fun (congr_arg (fun z : ℓ^∞(ℕ, ℝ) ↦ (z : ℕ → ℝ)) heq) 0
    simp [exEllInftyX_apply, exEllInftyY_apply] at h0
  have hmid : ‖(1 / 2 : ℝ) • (exEllInftyX + exEllInftyY)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_exEllInftyX_add_exEllInftyY]
    norm_num
  exact hne ((strictConvexSpace_iff_midpoint_sphere.1 hSC) norm_exEllInftyX norm_exEllInftyY hmid)

/-- `ℓ^∞(ℕ, ℝ)` is not uniformly convex. -/
theorem lp_infty_not_uniformConvexSpace : ¬ UniformConvexSpace ℓ^∞(ℕ, ℝ) := fun _ ↦
  lp_infty_not_strictConvexSpace strictConvexSpace_of_uniformConvexSpace

/-- `L¹(ℝ)` with Lebesgue measure is not strictly convex. -/
theorem measureTheoryLp_one_volume_not_strictConvexSpace :
    ¬ StrictConvexSpace ℝ (Lp ℝ 1 (volume : Measure ℝ)) := by
  intro hSC
  have hs : MeasurableSet (Set.Ico (0 : ℝ) 1) := measurableSet_Ico
  have ht : MeasurableSet (Set.Ico (1 : ℝ) 2) := measurableSet_Ico
  have hμs : (volume : Measure ℝ) (Set.Ico 0 1) ≠ ∞ := by simp
  have hμt : (volume : Measure ℝ) (Set.Ico 1 2) ≠ ∞ := by simp
  let f : Lp ℝ 1 (volume : Measure ℝ) := indicatorConstLp 1 hs hμs 1
  let g : Lp ℝ 1 (volume : Measure ℝ) := indicatorConstLp 1 ht hμt 1
  have hf : ‖f‖ = 1 := by
    simp [f, norm_indicatorConstLp]
  have hg : ‖g‖ = 1 := by
    simp [g, norm_indicatorConstLp]
    norm_num
  have hne : f ≠ g := by
    intro hfg
    have hAE : Set.Ico (0 : ℝ) 1 =ᵐ[volume] Set.Ico (1 : ℝ) 2 :=
      (indicatorConstLp_inj hs hμs ht hμt one_ne_zero).mp hfg
    have hmem : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Set.Ioo (0 : ℝ) 1 := by
      filter_upwards [hAE] with x hx hxo
      have hx1 : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hxo.1.le, hxo.2⟩
      have hx2 : x ∈ Set.Ico (1 : ℝ) 2 := hx.mp hx1
      linarith [hxo.2, hx2.1]
    have hzero : (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1) = 0 :=
      measure_eq_zero_iff_ae_notMem.2 hmem
    have hpos : (0 : ℝ≥0∞) < (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1) := by simp
    exact hpos.ne' hzero
  have hsum : ‖f + g‖ = 2 := by
    have hdisj : Disjoint (Set.Ico (0 : ℝ) 1) (Set.Ico (1 : ℝ) 2) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      linarith [hx1.2, hx2.1]
    have hunion : Set.Ico (0 : ℝ) 1 ∪ Set.Ico (1 : ℝ) 2 = Set.Ico (0 : ℝ) 2 := by
      ext x
      simp only [Set.mem_union, Set.mem_Ico]
      constructor
      · rintro (⟨h0, _⟩ | ⟨h1, h2⟩)
        · exact ⟨h0, by linarith⟩
        · exact ⟨by linarith, h2⟩
      · rintro ⟨h0, h2⟩
        rcases lt_or_ge x 1 with h1 | h1
        · exact Or.inl ⟨h0, h1⟩
        · exact Or.inr ⟨h1, h2⟩
    have hfg : f + g = indicatorConstLp 1 (hs.union ht) (by finiteness) 1 :=
      (indicatorConstLp_disjoint_union hs ht hμs hμt hdisj 1).symm
    rw [hfg, norm_indicatorConstLp (by norm_num) (by norm_num), hunion]
    simp
  have hmid : ‖(1 / 2 : ℝ) • (f + g)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hsum]
    norm_num
  exact hne ((strictConvexSpace_iff_midpoint_sphere.1 hSC) hf hg hmid)

/-- `L¹(ℝ)` with Lebesgue measure is not uniformly convex. -/
theorem measureTheoryLp_one_volume_not_uniformConvexSpace :
    ¬ UniformConvexSpace (Lp ℝ 1 (volume : Measure ℝ)) := fun _ ↦
  measureTheoryLp_one_volume_not_strictConvexSpace strictConvexSpace_of_uniformConvexSpace

/-- `L^∞(ℝ)` with Lebesgue measure is not strictly convex. -/
theorem measureTheoryLp_infty_volume_not_strictConvexSpace :
    ¬ StrictConvexSpace ℝ (Lp ℝ ∞ (volume : Measure ℝ)) := by
  intro hSC
  have hs : MeasurableSet (Set.Icc (0 : ℝ) 2) := measurableSet_Icc
  have ht : MeasurableSet (Set.Icc (1 : ℝ) 3) := measurableSet_Icc
  have hμs : (volume : Measure ℝ) (Set.Icc 0 2) ≠ ∞ := by simp
  have hμt : (volume : Measure ℝ) (Set.Icc 1 3) ≠ ∞ := by simp
  let f : Lp ℝ ∞ (volume : Measure ℝ) := indicatorConstLp ∞ hs hμs 1
  let g : Lp ℝ ∞ (volume : Measure ℝ) := indicatorConstLp ∞ ht hμt 1
  have hf : ‖f‖ = 1 := by
    have hne0 : (volume : Measure ℝ) (Set.Icc 0 2) ≠ 0 := by simp
    simpa using norm_indicatorConstLp_top (hs := hs) (hμs := hμs) (c := (1 : ℝ)) hne0
  have hg : ‖g‖ = 1 := by
    have hne0 : (volume : Measure ℝ) (Set.Icc 1 3) ≠ 0 := by simp
    simpa using norm_indicatorConstLp_top (hs := ht) (hμs := hμt) (c := (1 : ℝ)) hne0
  have hne : f ≠ g := by
    intro hfg
    have hAE : Set.Icc (0 : ℝ) 2 =ᵐ[volume] Set.Icc (1 : ℝ) 3 :=
      (indicatorConstLp_inj hs hμs ht hμt one_ne_zero).mp hfg
    have hmem : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Set.Ioo (0 : ℝ) 1 := by
      filter_upwards [hAE] with x hx hxo
      have hx1 : x ∈ Set.Icc (0 : ℝ) 2 := ⟨hxo.1.le, by linarith [hxo.2]⟩
      have hx2 : x ∈ Set.Icc (1 : ℝ) 3 := hx.mp hx1
      linarith [hxo.2, hx2.1]
    have hzero : (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1) = 0 :=
      measure_eq_zero_iff_ae_notMem.2 hmem
    have hpos : (0 : ℝ≥0∞) < (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1) := by simp
    exact hpos.ne' hzero
  have hsum : ‖f + g‖ = 2 := by
    refine le_antisymm ?_ ?_
    · calc
        ‖f + g‖ ≤ ‖f‖ + ‖g‖ := norm_add_le f g
        _ = 2 := by rw [hf, hg]; norm_num
    · have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo (1 : ℝ) 2 → ‖(f + g) x‖ = 2 := by
        filter_upwards [Lp.coeFn_add f g,
          indicatorConstLp_coeFn (p := ∞) (hs := hs) (hμs := hμs) (c := (1 : ℝ)),
          indicatorConstLp_coeFn (p := ∞) (hs := ht) (hμs := hμt) (c := (1 : ℝ))]
          with x hadd hf' hg' hx
        have hx1 : x ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hx2 : x ∈ Set.Icc (1 : ℝ) 3 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rw [hadd, Pi.add_apply, hf', hg', Set.indicator_of_mem hx1, Set.indicator_of_mem hx2]
        norm_num
      have hle : ∀ᵐ x ∂(volume : Measure ℝ), ‖(f + g) x‖ ≤ ‖f + g‖ := by
        filter_upwards [ae_le_eLpNormEssSup (f := ⇑(f + g)) (μ := (volume : Measure ℝ))]
          with x hx
        have h1 : ‖(f + g) x‖ₑ ≤ ‖f + g‖ₑ := by
          rw [Lp.eNorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable (f + g))]
          exact hx
        rw [← ofReal_norm, ← ofReal_norm] at h1
        exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 h1
      by_contra! hlt
      have hmem : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Set.Ioo (1 : ℝ) 2 := by
        filter_upwards [hae, hle] with x h1 h2 hx
        linarith [h1 hx]
      have hzero : (volume : Measure ℝ) (Set.Ioo (1 : ℝ) 2) = 0 :=
        measure_eq_zero_iff_ae_notMem.2 hmem
      have hpos : (0 : ℝ≥0∞) < (volume : Measure ℝ) (Set.Ioo (1 : ℝ) 2) := by simp
      exact hpos.ne' hzero
  have hmid : ‖(1 / 2 : ℝ) • (f + g)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hsum]
    norm_num
  exact hne ((strictConvexSpace_iff_midpoint_sphere.1 hSC) hf hg hmid)

/-- `L^∞(ℝ)` with Lebesgue measure is not uniformly convex. -/
theorem measureTheoryLp_infty_volume_not_uniformConvexSpace :
    ¬ UniformConvexSpace (Lp ℝ ∞ (volume : Measure ℝ)) := fun _ ↦
  measureTheoryLp_infty_volume_not_strictConvexSpace strictConvexSpace_of_uniformConvexSpace

end EndpointCounterexamples

end Papers.arxiv_2405_13463
