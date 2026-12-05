module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gargi Ghosh, Włodzimierz Zwonek,
   "Holomorphic retracts in the Lie ball and the tetrablock", arXiv:2406.18396 (v1),
   https://arxiv.org/abs/2406.18396. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Star
public import Papers.arxiv_2406_18396.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Set.Card
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Foundational Geometry and Proper Projection of the Tetrablock

This module establishes the foundational complex-analytic geometry of the symmetric rank-two matrix
ball $R_{III}(2)$ and the tetrablock $\mathbb{E} = \Lambda(R_{III}(2))$ under standard Lean axioms:

1. **Biholomorphism $\psi : L_3 \xrightarrow{\sim} R_{III}(2)$ and diagonal slice**:
   continuous linear isomorphism `lieBallThreeToSymmMatrixCLE`, biholomorphism from `lieBall 3`
   onto `symmMatrixTwoBall`, and bidisc slice `symmMatrixDiagSlice` matching `lieBallTwoSlice`.
2. **Abouhajar–White–Young characterizations and extremal functionals of $\mathbb{E}$**:
   inequality characterizations `mem_tetrablock_iff_snd` and `mem_tetrablock_iff_fst`,
   linear-fractional extremal functionals `tetrablockLeftInv₁` and `tetrablockLeftInv₂`,
   openness, boundedness, radial star-convexity, and $(1, 1, 2)$-quasibalancedness.
3. **Multiplicity-$2$ proper holomorphic projection $\Lambda : R_{III}(2) \to \mathbb{E}$**:
   exact critical set `criticalSet_tetrablockMap`, branch locus `criticalLocus_tetrablockMap`
   equal to `royalVariety`, and `isProperHolomorphicMultiplicity_tetrablockMap`.

## Main declarations

* `Papers.arxiv_2406_18396.symmMatrixEmbedCLM`,
  `Papers.arxiv_2406_18396.symmMatrixEmbed_injective`,
  `Papers.arxiv_2406_18396.lieBallThreeToSymmMatrixCLE`,
  `Papers.arxiv_2406_18396.isBiholomorphicOn_lieBallThreeToSymmMatrix`,
  `Papers.arxiv_2406_18396.symmMatrixDiagSlice`,
  `Papers.arxiv_2406_18396.symmMatrixDiagSlice_def`.
* `Papers.arxiv_2406_18396.mem_tetrablock_iff_snd`,
  `Papers.arxiv_2406_18396.mem_tetrablock_iff_fst`,
  `Papers.arxiv_2406_18396.mem_tetrablock_iff_forall_unitCircle`,
  `Papers.arxiv_2406_18396.mem_tetrablock_iff_forall_closedUnitDisc`,
  `Papers.arxiv_2406_18396.tetrablockLeftInv₁`,
  `Papers.arxiv_2406_18396.tetrablockLeftInv₁_def`,
  `Papers.arxiv_2406_18396.tetrablockLeftInv₂`,
  `Papers.arxiv_2406_18396.tetrablockLeftInv₂_def`,
  `Papers.arxiv_2406_18396.starConvex_tetrablock`.
* `Papers.arxiv_2406_18396.criticalSet_tetrablockMap`,
  `Papers.arxiv_2406_18396.criticalLocus_tetrablockMap`,
  `Papers.arxiv_2406_18396.isProperHolomorphicMultiplicity_tetrablockMap`.

## Source correspondence

* `main.tex`: Section 1.1 (lines 379–380) and Section 4.1
  (lines 662–666: $\psi : L_3 \to R_{III}(2)$, $\Lambda : R_{III}(2) \to \mathbb{E}$,
  $\mathcal{J}(\Lambda)$, and royal variety $\mathcal{R}$).

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ComplexConjugate Matrix

namespace Papers.arxiv_2406_18396

section BasicGeometry

private lemma fin3_eq {x y : Fin 3 → ℂ} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y := by ext i; fin_cases i <;> assumption

private lemma norm_sq_symmMatrixEmbed (a : Fin 3 → ℂ) :
    ‖symmMatrixEmbed a‖ ^ 2 = ‖a 0‖ ^ 2 + 2 * ‖a 1‖ ^ 2 + ‖a 2‖ ^ 2 := by
  rw [symmMatrixEmbed_def, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Complex.ofLp_toMatrixTwo_symm, Matrix.of_apply]; ring

private lemma det_toMatrixTwo_symmMatrixEmbed (a : Fin 3 → ℂ) :
    (Complex.toMatrixTwo (symmMatrixEmbed a)).det = a 0 * a 2 - (a 1) ^ 2 := by
  rw [symmMatrixEmbed_def, Complex.toMatrixTwo_toMatrixTwo_symm, Matrix.det_fin_two]
  simp only [Matrix.of_apply]; ring

/-- Trace-determinant characterization of $R_{III}(2)$ (`symmMatrixTwoBall`). -/
theorem mem_symmMatrixTwoBall_iff_ineq {a : Fin 3 → ℂ} :
    a ∈ symmMatrixTwoBall ↔ ‖a 0‖ ^ 2 + 2 * ‖a 1‖ ^ 2 + ‖a 2‖ ^ 2 < 2 ∧
      0 < 1 - (‖a 0‖ ^ 2 + 2 * ‖a 1‖ ^ 2 + ‖a 2‖ ^ 2) + ‖a 0 * a 2 - (a 1) ^ 2‖ ^ 2 := by
  rw [mem_symmMatrixTwoBall_iff, Complex.mem_matrixTwoBall_iff, norm_sq_symmMatrixEmbed,
    det_toMatrixTwo_symmMatrixEmbed]

/-- Continuous $\mathbb{C}$-linear embedding of `Fin 3 → ℂ` as symmetric $2 \times 2$ matrices. -/
noncomputable def symmMatrixEmbedCLM : (Fin 3 → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := symmMatrixEmbed
      map_add' := fun a b ↦ by
        rw [symmMatrixEmbed_def, symmMatrixEmbed_def, symmMatrixEmbed_def, ← map_add]
        congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
      map_smul' := fun c a ↦ by
        rw [symmMatrixEmbed_def, symmMatrixEmbed_def, RingHom.id_apply, ← map_smul]
        congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp }

@[simp, grind =] lemma symmMatrixEmbedCLM_apply (a : Fin 3 → ℂ) :
    symmMatrixEmbedCLM a = symmMatrixEmbed a := rfl

/-- The symmetric matrix embedding `symmMatrixEmbed` is injective. -/
theorem symmMatrixEmbed_injective : Injective symmMatrixEmbed := fun a b h ↦ by
  have hm := congrArg Complex.toMatrixTwo h
  rw [symmMatrixEmbed_def, symmMatrixEmbed_def, Complex.toMatrixTwo_toMatrixTwo_symm,
    Complex.toMatrixTwo_toMatrixTwo_symm] at hm
  exact fin3_eq (by simpa using congrFun (congrFun hm 0) 0)
    (by simpa using congrFun (congrFun hm 0) 1) (by simpa using congrFun (congrFun hm 1) 1)

/-- The origin belongs to `symmMatrixTwoBall`. -/
theorem zero_mem_symmMatrixTwoBall : (0 : Fin 3 → ℂ) ∈ symmMatrixTwoBall := by
  rw [mem_symmMatrixTwoBall_iff_ineq]; norm_num

/-- `symmMatrixTwoBall` is open in `Fin 3 → ℂ`. -/
theorem isOpen_symmMatrixTwoBall : IsOpen symmMatrixTwoBall :=
  Complex.isOpen_matrixTwoBall.preimage symmMatrixEmbedCLM.continuous

private lemma norm_sq_row_lt_one {a : Fin 3 → ℂ} (ha : a ∈ symmMatrixTwoBall) :
    ‖a 0‖ ^ 2 + ‖a 1‖ ^ 2 < 1 ∧ ‖a 1‖ ^ 2 + ‖a 2‖ ^ 2 < 1 := by
  have hcontr := Complex.mem_matrixTwoBall_iff_norm_mulVec_lt_one.mp
    (mem_symmMatrixTwoBall_iff.mp ha)
  have he0 : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℂ (Fin 2))‖ = 1 := by
    have hsq : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℂ (Fin 2))]
  have he1 : ‖(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℂ (Fin 2))‖ = 1 := by
    have hsq : ‖(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℂ (Fin 2))]
  have hc0 := hcontr _ he0; have hc1 := hcontr _ he1
  rw [symmMatrixEmbed_def, Complex.toMatrixTwo_toMatrixTwo_symm] at hc0 hc1
  refine ⟨?_, ?_⟩
  · have h := (sq_lt_one_iff₀ (norm_nonneg _)).mpr hc0
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  · have h := (sq_lt_one_iff₀ (norm_nonneg _)).mpr hc1
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h

/-- Every coordinate of $a \in R_{III}(2)$ has modulus strictly less than $1$. -/
theorem norm_lt_one_of_mem_symmMatrixTwoBall {a : Fin 3 → ℂ} (ha : a ∈ symmMatrixTwoBall) :
    ‖a 0‖ < 1 ∧ ‖a 1‖ < 1 ∧ ‖a 2‖ < 1 := by
  obtain ⟨hsq0, hsq1⟩ := norm_sq_row_lt_one ha
  exact ⟨by nlinarith [norm_nonneg (a 0)], by nlinarith [norm_nonneg (a 1)],
    by nlinarith [norm_nonneg (a 2)]⟩

/-- `symmMatrixTwoBall` is contained in the open unit tridisc `ball (0 : Fin 3 → ℂ) 1`. -/
theorem symmMatrixTwoBall_subset_ball : symmMatrixTwoBall ⊆ ball (0 : Fin 3 → ℂ) 1 := fun a ha ↦ by
  obtain ⟨h0, h1, h2⟩ := norm_lt_one_of_mem_symmMatrixTwoBall ha
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]; intro i; fin_cases i <;> assumption

/-- `symmMatrixTwoBall` is bounded. -/
theorem isBounded_symmMatrixTwoBall : Bornology.IsBounded symmMatrixTwoBall :=
  (isBounded_ball (x := (0 : Fin 3 → ℂ)) (r := 1)).subset symmMatrixTwoBall_subset_ball

/-- `symmMatrixTwoBall` is convex over `ℝ`. -/
theorem convex_symmMatrixTwoBall : Convex ℝ symmMatrixTwoBall :=
  Complex.convex_matrixTwoBall.linear_preimage (symmMatrixEmbedCLM.restrictScalars ℝ).toLinearMap

/-- `symmMatrixTwoBall` is balanced over `ℂ`. -/
theorem balanced_symmMatrixTwoBall : Balanced ℂ symmMatrixTwoBall := by
  rintro c hc _ ⟨a, ha, rfl⟩
  rw [mem_symmMatrixTwoBall_iff, ← symmMatrixEmbedCLM_apply, map_smul]
  exact Complex.balanced_matrixTwoBall c hc ⟨symmMatrixEmbed a, ha, rfl⟩

/-- `symmMatrixTwoBall` is connected. -/
theorem isConnected_symmMatrixTwoBall : IsConnected symmMatrixTwoBall :=
  ⟨⟨0, zero_mem_symmMatrixTwoBall⟩, convex_symmMatrixTwoBall.isPreconnected⟩

/-- Continuous $\mathbb{C}$-linear isomorphism realizing `lieBallThreeToSymmMatrix`. -/
noncomputable def lieBallThreeToSymmMatrixCLE : EuclideanSpace ℂ (Fin 3) ≃L[ℂ] (Fin 3 → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := lieBallThreeToSymmMatrix
      invFun := fun a ↦ WithLp.toLp 2 ![(a 0 - a 2) / 2, -Complex.I * (a 0 + a 2) / 2, a 1]
      map_add' := fun z w ↦ by
        rw [lieBallThreeToSymmMatrix_def, lieBallThreeToSymmMatrix_def,
          lieBallThreeToSymmMatrix_def]
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c z ↦ by
        rw [lieBallThreeToSymmMatrix_def, lieBallThreeToSymmMatrix_def, RingHom.id_apply]
        ext i; fin_cases i <;> simp <;> ring
      left_inv := fun z ↦ by
        rw [lieBallThreeToSymmMatrix_def]; ext i; fin_cases i
        · simp
        · simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
          calc -Complex.I * (z.ofLp 0 + Complex.I * z.ofLp 1 + (-z.ofLp 0 + Complex.I * z.ofLp 1))
                / 2 = -(Complex.I ^ 2) * z.ofLp 1 := by ring
            _ = z.ofLp 1 := by simp
        · simp
      right_inv := fun a ↦ by
        rw [lieBallThreeToSymmMatrix_def]; ext i; fin_cases i
        · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
          calc (a 0 - a 2) / 2 + Complex.I * (-Complex.I * (a 0 + a 2) / 2)
              = (a 0 - a 2) / 2 - Complex.I ^ 2 * (a 0 + a 2) / 2 := by ring
            _ = a 0 := by simp; ring
        · simp
        · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
          calc -((a 0 - a 2) / 2) + Complex.I * (-Complex.I * (a 0 + a 2) / 2)
              = -((a 0 - a 2) / 2) - Complex.I ^ 2 * (a 0 + a 2) / 2 := by ring
            _ = a 2 := by simp; ring }

@[simp] lemma coe_lieBallThreeToSymmMatrixCLE :
    (lieBallThreeToSymmMatrixCLE : EuclideanSpace ℂ (Fin 3) → (Fin 3 → ℂ)) =
      lieBallThreeToSymmMatrix := rfl

@[simp] lemma lieBallThreeToSymmMatrixCLE_apply (z : EuclideanSpace ℂ (Fin 3)) :
    lieBallThreeToSymmMatrixCLE z = lieBallThreeToSymmMatrix z := rfl

private lemma parallelogram_iz (u v : ℂ) :
    ‖u + Complex.I * v‖ ^ 2 + ‖-u + Complex.I * v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

/-- `lieBallThreeToSymmMatrix` maps $z$ into $R_{III}(2)$ if and only if $z \in L_3$. -/
theorem mem_symmMatrixTwoBall_lieBallThreeToSymmMatrix_iff {z : EuclideanSpace ℂ (Fin 3)} :
    lieBallThreeToSymmMatrix z ∈ symmMatrixTwoBall ↔ z ∈ lieBall 3 := by
  rw [mem_symmMatrixTwoBall_iff_ineq, mem_lieBall_iff, lieBallThreeToSymmMatrix_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  have hsum : ‖z‖ ^ 2 = ‖z.ofLp 0‖ ^ 2 + ‖z.ofLp 1‖ ^ 2 + ‖z.ofLp 2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hnorm : ‖z.ofLp 0 + Complex.I * z.ofLp 1‖ ^ 2 + 2 * ‖z.ofLp 2‖ ^ 2 +
      ‖-z.ofLp 0 + Complex.I * z.ofLp 1‖ ^ 2 = 2 * ‖z‖ ^ 2 := by
    linarith [parallelogram_iz (z.ofLp 0) (z.ofLp 1)]
  have hdet : (z.ofLp 0 + Complex.I * z.ofLp 1) * (-z.ofLp 0 + Complex.I * z.ofLp 1) -
      z.ofLp 2 ^ 2 = -complexQuadForm z := by
    rw [complexQuadForm_def, Fin.sum_univ_three]
    calc (z.ofLp 0 + Complex.I * z.ofLp 1) * (-z.ofLp 0 + Complex.I * z.ofLp 1) - z.ofLp 2 ^ 2
        = -(z.ofLp 0 ^ 2) + Complex.I ^ 2 * z.ofLp 1 ^ 2 - z.ofLp 2 ^ 2 := by ring
      _ = -(z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2 + z.ofLp 2 ^ 2) := by simp; ring
  rw [hnorm, hdet, norm_neg]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by nlinarith [norm_nonneg z],
    by linarith⟩⟩
  by_contra hge; push Not at hge; nlinarith [norm_nonneg z]

/-- `lieBallThreeToSymmMatrix` maps $L_3$ onto $R_{III}(2)$. -/
theorem image_lieBallThreeToSymmMatrix :
    lieBallThreeToSymmMatrix '' lieBall 3 = symmMatrixTwoBall := by
  ext a; refine ⟨fun ⟨z, hz, e⟩ ↦ e ▸ mem_symmMatrixTwoBall_lieBallThreeToSymmMatrix_iff.mpr hz,
    fun ha ↦ ⟨lieBallThreeToSymmMatrixCLE.symm a, ?_,
      lieBallThreeToSymmMatrixCLE.apply_symm_apply a⟩⟩
  rwa [← mem_symmMatrixTwoBall_lieBallThreeToSymmMatrix_iff, ← lieBallThreeToSymmMatrixCLE_apply,
    lieBallThreeToSymmMatrixCLE.apply_symm_apply]

/-- `lieBallThreeToSymmMatrix` restricts to a bijection from $L_3$ onto $R_{III}(2)$. -/
theorem bijOn_lieBallThreeToSymmMatrix :
    BijOn lieBallThreeToSymmMatrix (lieBall 3) symmMatrixTwoBall := by
  rw [← image_lieBallThreeToSymmMatrix, ← coe_lieBallThreeToSymmMatrixCLE]
  exact lieBallThreeToSymmMatrixCLE.injective.bijOn_image

/-- `lieBallThreeToSymmMatrix` is a biholomorphism from $L_3$ onto $R_{III}(2)$. -/
theorem isBiholomorphicOn_lieBallThreeToSymmMatrix :
    Complex.IsBiholomorphicOn lieBallThreeToSymmMatrix (lieBall 3) symmMatrixTwoBall := by
  rw [← image_lieBallThreeToSymmMatrix, ← coe_lieBallThreeToSymmMatrixCLE]
  exact lieBallThreeToSymmMatrixCLE.isBiholomorphicOn (lieBall 3)

/-- The diagonal bidisc slice $\{a \in R_{III}(2) : a_1 = 0\}$ inside $R_{III}(2)$. -/
def symmMatrixDiagSlice : Set (Fin 3 → ℂ) := {a ∈ symmMatrixTwoBall | a 1 = 0}
/-- Definitional unfolding of `symmMatrixDiagSlice`. -/
lemma symmMatrixDiagSlice_def : symmMatrixDiagSlice = {a ∈ symmMatrixTwoBall | a 1 = 0} := rfl
@[simp, grind =] lemma mem_symmMatrixDiagSlice_iff {a : Fin 3 → ℂ} :
    a ∈ symmMatrixDiagSlice ↔ a ∈ symmMatrixTwoBall ∧ a 1 = 0 := Iff.rfl

/-- Explicit bidisc coordinate characterization of `symmMatrixDiagSlice`. -/
theorem mem_symmMatrixDiagSlice_iff_norm_lt_one {a : Fin 3 → ℂ} :
    a ∈ symmMatrixDiagSlice ↔ ‖a 0‖ < 1 ∧ a 1 = 0 ∧ ‖a 2‖ < 1 := by
  rw [mem_symmMatrixDiagSlice_iff]
  refine ⟨fun ⟨ha, ha1⟩ ↦ ⟨(norm_lt_one_of_mem_symmMatrixTwoBall ha).1, ha1,
    (norm_lt_one_of_mem_symmMatrixTwoBall ha).2.2⟩, fun ⟨h0, h1, h2⟩ ↦ ⟨?_, h1⟩⟩
  rw [mem_symmMatrixTwoBall_iff_ineq, h1]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    sub_zero, norm_mul, mul_pow]
  have h0sq : ‖a 0‖ ^ 2 < 1 := sq_lt_one_iff₀ (norm_nonneg _) |>.mpr h0
  have h2sq : ‖a 2‖ ^ 2 < 1 := sq_lt_one_iff₀ (norm_nonneg _) |>.mpr h2
  exact ⟨by linarith, by nlinarith⟩

/-- `lieBallThreeToSymmMatrix` maps $L_2 \times \{0\}$ onto `{a ∈ symmMatrixTwoBall | a 1 = 0}`. -/
theorem image_lieBallThreeToSymmMatrix_twoSlice :
    lieBallThreeToSymmMatrix '' lieBallTwoSlice = {a ∈ symmMatrixTwoBall | a 1 = 0} := by
  have hslice (z : EuclideanSpace ℂ (Fin 3)) :
      z ∈ lieBallTwoSlice ↔ z ∈ lieBall 3 ∧ z.ofLp 2 = 0 := by
    rw [lieBallTwoSlice_def, Set.mem_ofPred_eq, mem_lieBall_iff, mem_lieBall_iff]
    set z2 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ z.ofLp ⟨i.val, by omega⟩)
    have hnsq (hz2 : z.ofLp 2 = 0) : ‖z2‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_three, hz2]; simp [z2]
    have hq (hz2 : z.ofLp 2 = 0) : complexQuadForm z2 = complexQuadForm z := by
      rw [complexQuadForm_def, complexQuadForm_def, Fin.sum_univ_two, Fin.sum_univ_three, hz2]
      simp [z2]
    refine ⟨fun ⟨⟨hn, hqf⟩, hz2⟩ ↦ ⟨⟨?_, by rwa [← hnsq hz2, ← hq hz2]⟩, hz2⟩,
      fun ⟨⟨hn, hqf⟩, hz2⟩ ↦ ⟨⟨?_, by rwa [hnsq hz2, hq hz2]⟩, hz2⟩⟩
    · exact (sq_lt_one_iff₀ (norm_nonneg _)).mp (hnsq hz2 ▸ (sq_lt_one_iff₀ (norm_nonneg _)).mpr hn)
    · exact (sq_lt_one_iff₀ (norm_nonneg _)).mp (hnsq hz2 ▸ (sq_lt_one_iff₀ (norm_nonneg _)).mpr hn)
  ext a; simp only [Set.mem_ofPred_eq, mem_image, hslice]
  refine ⟨fun ⟨z, ⟨hz, hz2⟩, e⟩ ↦ e ▸ ⟨mem_symmMatrixTwoBall_lieBallThreeToSymmMatrix_iff.mpr hz,
    by rw [lieBallThreeToSymmMatrix_def]; simpa using hz2⟩, fun ⟨ha, ha1⟩ ↦
    ⟨lieBallThreeToSymmMatrixCLE.symm a, ⟨?_, ?_⟩, lieBallThreeToSymmMatrixCLE.apply_symm_apply a⟩⟩
  · rwa [← mem_symmMatrixTwoBall_lieBallThreeToSymmMatrix_iff, ← lieBallThreeToSymmMatrixCLE_apply,
      lieBallThreeToSymmMatrixCLE.apply_symm_apply]
  · have h := congrFun (lieBallThreeToSymmMatrixCLE.apply_symm_apply a) 1
    rw [lieBallThreeToSymmMatrixCLE_apply, lieBallThreeToSymmMatrix_def] at h; simpa [ha1] using h

private lemma tetrablock_master_identity (x₁ x₂ x₃ : ℂ) :
    ((1 - ‖x₂‖ ^ 2) - ‖x₁ * x₂ - x₃‖) ^ 2 - ‖x₁ - conj x₂ * x₃‖ ^ 2 =
      (1 - ‖x₂‖ ^ 2) * (1 - (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 + 2 * ‖x₁ * x₂ - x₃‖) + ‖x₃‖ ^ 2) := by
  have hdiff : ‖x₁ - conj x₂ * x₃‖ ^ 2 - ‖x₁ * x₂ - x₃‖ ^ 2 =
      (1 - ‖x₂‖ ^ 2) * (‖x₁‖ ^ 2 - ‖x₃‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  linear_combination -hdiff

private lemma norm_last_lt_one_of_snd {x : Fin 3 → ℂ}
    (hineq : ‖x 0 - conj (x 1) * x 2‖ + ‖x 0 * x 1 - x 2‖ < 1 - ‖x 1‖ ^ 2) :
    ‖x 1‖ < 1 ∧ ‖x 2‖ < 1 := by
  have h1x1 : 0 < 1 - ‖x 1‖ ^ 2 := by
    linarith [norm_nonneg (x 0 - conj (x 1) * x 2), norm_nonneg (x 0 * x 1 - x 2)]
  have hx1 : ‖x 1‖ < 1 := by by_contra hge; push Not at hge; nlinarith [norm_nonneg (x 1)]
  have hdecomp : ((1 - ‖x 1‖ ^ 2 : ℝ) : ℂ) * x 2 =
      -(x 0 * x 1 - x 2) + x 1 * (x 0 - conj (x 1) * x 2) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    ring
  have hn := congrArg norm hdecomp
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1x1.le] at hn
  have htri : (1 - ‖x 1‖ ^ 2) * ‖x 2‖ ≤ ‖x 0 * x 1 - x 2‖ + ‖x 1‖ * ‖x 0 - conj (x 1) * x 2‖ := by
    rw [hn]; exact (norm_add_le _ _).trans_eq (by rw [norm_neg, norm_mul])
  have hle1 := mul_le_of_le_one_left (norm_nonneg (x 0 - conj (x 1) * x 2)) hx1.le
  exact ⟨hx1, by nlinarith⟩

/-- Abouhajar–White–Young characterization of `tetrablock` in $x_1$:
$x \in \mathbb{E} \iff \|x_0 - \overline{x_1} x_2\| + \|x_0 x_1 - x_2\| < 1 - \|x_1\|^2$. -/
theorem mem_tetrablock_iff_snd {x : Fin 3 → ℂ} :
    x ∈ tetrablock ↔ ‖x 0 - conj (x 1) * x 2‖ + ‖x 0 * x 1 - x 2‖ < 1 - ‖x 1‖ ^ 2 := by
  rw [tetrablock_def, mem_image]; constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨-, -, ha2_lt⟩ := norm_lt_one_of_mem_symmMatrixTwoBall ha
    have hsq12 : ‖a 1‖ ^ 2 + ‖a 2‖ ^ 2 < 1 := (norm_sq_row_lt_one ha).2
    rw [mem_symmMatrixTwoBall_iff_ineq] at ha; rw [tetrablockMap_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    have hnorm_a1 : ‖a 0 * a 2 - (a 0 * a 2 - a 1 ^ 2)‖ = ‖a 1‖ ^ 2 := by
      rw [show a 0 * a 2 - (a 0 * a 2 - a 1 ^ 2) = a 1 ^ 2 by ring, norm_pow]
    have hid := tetrablock_master_identity (a 0) (a 2) (a 0 * a 2 - a 1 ^ 2)
    rw [hnorm_a1] at hid ⊢
    have h1a2 : 0 < 1 - ‖a 2‖ ^ 2 := by nlinarith [sq_lt_one_iff₀ (norm_nonneg _) |>.mpr ha2_lt]
    have hprod : 0 < ((1 - ‖a 2‖ ^ 2) - ‖a 1‖ ^ 2) ^ 2 -
        ‖a 0 - conj (a 2) * (a 0 * a 2 - a 1 ^ 2)‖ ^ 2 := by
      rw [hid]; exact mul_pos h1a2 (by linarith [ha.2])
    nlinarith [norm_nonneg (a 0 - conj (a 2) * (a 0 * a 2 - a 1 ^ 2))]
  · intro hineq
    obtain ⟨hx1_lt, hx2_lt⟩ := norm_last_lt_one_of_snd hineq
    have h1x1 : 0 < 1 - ‖x 1‖ ^ 2 := by nlinarith [sq_lt_one_iff₀ (norm_nonneg _) |>.mpr hx1_lt]
    let s : ℂ := Complex.sqrt (x 0 * x 1 - x 2)
    have hs_sq : s ^ 2 = x 0 * x 1 - x 2 := Complex.sq_sqrt _
    have hs_norm : ‖s‖ ^ 2 = ‖x 0 * x 1 - x 2‖ := by rw [← norm_pow, hs_sq]
    refine ⟨![x 0, s, x 1], ?_, ?_⟩
    · rw [mem_symmMatrixTwoBall_iff_ineq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, hs_norm, hs_sq, show x 0 * x 1 - (x 0 * x 1 - x 2) = x 2 by ring]
      have hid := tetrablock_master_identity (x 0) (x 1) (x 2)
      have hlhs : 0 < ((1 - ‖x 1‖ ^ 2) - ‖x 0 * x 1 - x 2‖) ^ 2 - ‖x 0 - conj (x 1) * x 2‖ ^ 2 := by
        nlinarith [norm_nonneg (x 0 - conj (x 1) * x 2)]
      have hrhs : 0 < 1 - (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + 2 * ‖x 0 * x 1 - x 2‖) + ‖x 2‖ ^ 2 := by
        nlinarith
      have hx2_sq : ‖x 2‖ ^ 2 < 1 := sq_lt_one_iff₀ (norm_nonneg _) |>.mpr hx2_lt
      exact ⟨by linarith, by linarith⟩
    · rw [tetrablockMap_def]; refine fin3_eq (by simp) (by simp) ?_
      simp [hs_sq]

/-- Coordinate-swap symmetry $(x_0, x_1, x_2) \mapsto (x_1, x_0, x_2)$ of `tetrablock`. -/
theorem swap_mem_tetrablock_iff {x : Fin 3 → ℂ} :
    ![x 1, x 0, x 2] ∈ tetrablock ↔ x ∈ tetrablock := by
  have haux {y : Fin 3 → ℂ} (hy : y ∈ tetrablock) : ![y 1, y 0, y 2] ∈ tetrablock := by
    rw [tetrablock_def] at hy ⊢; rcases hy with ⟨a, ha, rfl⟩
    refine ⟨![a 2, a 1, a 0], ?_, ?_⟩
    · rw [mem_symmMatrixTwoBall_iff_ineq] at ha ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      exact ⟨by linarith [ha.1], by rw [mul_comm (a 2) (a 0)]; linarith [ha.2]⟩
    · rw [tetrablockMap_def, tetrablockMap_def]
      exact fin3_eq (by simp) (by simp) (by simp [mul_comm])
  refine ⟨fun h ↦ ?_, haux⟩
  have hh := haux h
  rwa [show (![![x 1, x 0, x 2] 1, ![x 1, x 0, x 2] 0, ![x 1, x 0, x 2] 2] : Fin 3 → ℂ) = x from
    fin3_eq rfl rfl rfl] at hh

/-- Abouhajar–White–Young characterization of `tetrablock` in $x_0$:
$x \in \mathbb{E} \iff \|x_1 - \overline{x_0} x_2\| + \|x_0 x_1 - x_2\| < 1 - \|x_0\|^2$. -/
theorem mem_tetrablock_iff_fst {x : Fin 3 → ℂ} :
    x ∈ tetrablock ↔ ‖x 1 - conj (x 0) * x 2‖ + ‖x 0 * x 1 - x 2‖ < 1 - ‖x 0‖ ^ 2 := by
  rw [← swap_mem_tetrablock_iff, mem_tetrablock_iff_snd]; simp [mul_comm]

/-- First family of linear-fractional extremal functionals
$\Phi_{1, \omega}(x) = (x_0 - \omega x_2) / (1 - \omega x_1)$ on `tetrablock`. -/
noncomputable def tetrablockLeftInv₁ (ω : ℂ) (x : Fin 3 → ℂ) : ℂ :=
  (x 0 - ω * x 2) / (1 - ω * x 1)
/-- Definitional unfolding of `tetrablockLeftInv₁`. -/
lemma tetrablockLeftInv₁_def (ω : ℂ) (x : Fin 3 → ℂ) :
    tetrablockLeftInv₁ ω x = (x 0 - ω * x 2) / (1 - ω * x 1) := rfl
@[simp, grind =] lemma tetrablockLeftInv₁_apply (ω : ℂ) (x : Fin 3 → ℂ) :
    tetrablockLeftInv₁ ω x = (x 0 - ω * x 2) / (1 - ω * x 1) := rfl

/-- Second family of linear-fractional extremal functionals
$\Phi_{2, \omega}(x) = (x_1 - \omega x_2) / (1 - \omega x_0)$ on `tetrablock`. -/
noncomputable def tetrablockLeftInv₂ (ω : ℂ) (x : Fin 3 → ℂ) : ℂ :=
  (x 1 - ω * x 2) / (1 - ω * x 0)
/-- Definitional unfolding of `tetrablockLeftInv₂`. -/
lemma tetrablockLeftInv₂_def (ω : ℂ) (x : Fin 3 → ℂ) :
    tetrablockLeftInv₂ ω x = (x 1 - ω * x 2) / (1 - ω * x 0) := rfl
@[simp, grind =] lemma tetrablockLeftInv₂_apply (ω : ℂ) (x : Fin 3 → ℂ) :
    tetrablockLeftInv₂ ω x = (x 1 - ω * x 2) / (1 - ω * x 0) := rfl

private lemma moebius_tetrablock_identity {x₁ x₂ x₃ ω : ℂ} (hden : 1 - ω * x₂ ≠ 0) :
    ((1 - ‖x₂‖ ^ 2 : ℝ) : ℂ) * ((x₁ - ω * x₃) / (1 - ω * x₂)) =
      (x₁ - conj x₂ * x₃) + ((ω - conj x₂) / (1 - ω * x₂)) * (x₁ * x₂ - x₃) := by
  rw [Complex.ofReal_sub, Complex.ofReal_one, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  refine mul_right_cancel₀ hden ?_
  rw [mul_assoc, div_mul_cancel₀ _ hden, add_mul, mul_right_comm ((ω - conj x₂) / _),
    div_mul_cancel₀ _ hden]
  ring

private lemma unit_phase_align (p q : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ ‖p + u * q‖ = ‖p‖ + ‖q‖ := by
  by_cases hp : p = 0
  · subst hp; exact ⟨1, norm_one, by simp⟩
  · by_cases hq : q = 0
    · subst hq; exact ⟨1, norm_one, by simp⟩
    · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp; have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
      let up : ℂ := p / (‖p‖ : ℂ); let uq : ℂ := q / (‖q‖ : ℂ)
      have hup : ‖up‖ = 1 := by simp [up, div_self hp_pos.ne']
      have huq : ‖uq‖ = 1 := by simp [uq, div_self hq_pos.ne']
      have huq_ne : uq ≠ 0 := norm_pos_iff.mp (huq ▸ zero_lt_one)
      refine ⟨up / uq, by rw [norm_div, hup, huq, div_one], ?_⟩
      have hp_eq : p = (‖p‖ : ℂ) * up := by
        simp [up, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp_pos.ne')]
      have hq_eq : q = (‖q‖ : ℂ) * uq := by
        simp [uq, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hq_pos.ne')]
      have heq : p + (up / uq) * q = ((‖p‖ + ‖q‖ : ℝ) : ℂ) * up := by
        conv_lhs => rw [hp_eq, hq_eq]
        rw [show (‖p‖ : ℂ) * up + up / uq * ((‖q‖ : ℂ) * uq) =
          (‖p‖ : ℂ) * up + (‖q‖ : ℂ) * ((up / uq) * uq) by ring,
          div_mul_cancel₀ _ huq_ne, Complex.ofReal_add]; ring
      rw [heq, norm_mul, hup, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma norm_leftInv₁_lt_one_of_snd {x : Fin 3 → ℂ}
    (hineq : ‖x 0 - conj (x 1) * x 2‖ + ‖x 0 * x 1 - x 2‖ < 1 - ‖x 1‖ ^ 2) :
    ‖x 1‖ < 1 ∧ ∀ ω : ℂ, ‖ω‖ ≤ 1 → ‖(x 0 - ω * x 2) / (1 - ω * x 1)‖ < 1 := by
  have hx1 : ‖x 1‖ < 1 := (norm_last_lt_one_of_snd hineq).1
  have h1x1 : 0 < 1 - ‖x 1‖ ^ 2 := by nlinarith [sq_lt_one_iff₀ (norm_nonneg _) |>.mpr hx1]
  refine ⟨hx1, fun ω hω ↦ ?_⟩
  have hden : 1 - ω * x 1 ≠ 0 := fun h0 ↦ by
    have h1 : ‖ω * x 1‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    rw [norm_mul] at h1; nlinarith [norm_nonneg ω, norm_nonneg (x 1)]
  have hz_norm : ‖(ω - conj (x 1)) / (1 - ω * x 1)‖ ≤ 1 := by
    have hdiff : ‖1 - ω * x 1‖ ^ 2 - ‖ω - conj (x 1)‖ ^ 2 =
        (1 - ‖x 1‖ ^ 2) * (1 - ‖ω‖ ^ 2) := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im]; ring
    have hden_pos : 0 < ‖1 - ω * x 1‖ := norm_pos_iff.mpr hden
    have h1ω : 0 ≤ 1 - ‖ω‖ ^ 2 := by nlinarith [norm_nonneg ω]
    rw [norm_div, div_le_one hden_pos]
    nlinarith [mul_nonneg h1x1.le h1ω, norm_nonneg (ω - conj (x 1))]
  have hid := congrArg norm (moebius_tetrablock_identity (x₁ := x 0) (x₂ := x 1) (x₃ := x 2) hden)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1x1.le] at hid
  have hmul_le := mul_le_of_le_one_left (norm_nonneg (x 0 * x 1 - x 2)) hz_norm
  have hle : (1 - ‖x 1‖ ^ 2) * ‖(x 0 - ω * x 2) / (1 - ω * x 1)‖ ≤
      ‖x 0 - conj (x 1) * x 2‖ + ‖x 0 * x 1 - x 2‖ := by
    rw [hid]; exact (norm_add_le _ _).trans (by rw [norm_mul]; linarith)
  nlinarith

/-- Linear-fractional characterization of `tetrablock` on the unit circle $\mathbb{T}$. -/
theorem mem_tetrablock_iff_forall_unitCircle {x : Fin 3 → ℂ} :
    x ∈ tetrablock ↔ ‖x 1‖ < 1 ∧ ∀ ω : ℂ, ‖ω‖ = 1 → ‖(x 0 - ω * x 2) / (1 - ω * x 1)‖ < 1 := by
  rw [mem_tetrablock_iff_snd]
  refine ⟨fun h ↦ ⟨(norm_leftInv₁_lt_one_of_snd h).1,
    fun ω hω ↦ (norm_leftInv₁_lt_one_of_snd h).2 ω hω.le⟩, fun ⟨hx1, hω_all⟩ ↦ ?_⟩
  have h1x1 : 0 < 1 - ‖x 1‖ ^ 2 := by nlinarith [sq_lt_one_iff₀ (norm_nonneg (x 1)) |>.mpr hx1]
  obtain ⟨u, hu_norm, hu_eq⟩ := unit_phase_align (x 0 - conj (x 1) * x 2) (x 0 * x 1 - x 2)
  let ω : ℂ := (u + conj (x 1)) / (1 + x 1 * u)
  have hden_u : 1 + x 1 * u ≠ 0 := fun h0 ↦ by
    have h1 : ‖x 1 * u‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
    rw [norm_mul, hu_norm, mul_one] at h1; linarith
  have hω_norm : ‖ω‖ = 1 := by
    have hdiff : ‖1 + x 1 * u‖ ^ 2 - ‖u + conj (x 1)‖ ^ 2 = (1 - ‖x 1‖ ^ 2) * (1 - ‖u‖ ^ 2) := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
        Complex.one_im]; ring
    have hden_pos : 0 < ‖1 + x 1 * u‖ := norm_pos_iff.mpr hden_u
    rw [hu_norm, one_pow, sub_self, mul_zero] at hdiff
    rw [norm_div, div_eq_one_iff_eq hden_pos.ne']; nlinarith [norm_nonneg (u + conj (x 1))]
  have hden_ω : 1 - ω * x 1 ≠ 0 := fun h0 ↦ by
    have h1 : ‖ω * x 1‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    rw [norm_mul, hω_norm, one_mul] at h1; linarith
  have hz_eq : (ω - conj (x 1)) / (1 - ω * x 1) = u := by
    have h1 : (ω - conj (x 1)) * (1 + x 1 * u) = (1 - x 1 * conj (x 1)) * u := by
      dsimp only [ω]; rw [sub_mul, div_mul_cancel₀ _ hden_u]; ring
    have h2 : (1 - ω * x 1) * (1 + x 1 * u) = 1 - x 1 * conj (x 1) := by
      dsimp only [ω]
      calc (1 - (u + conj (x 1)) / (1 + x 1 * u) * x 1) * (1 + x 1 * u)
          = (1 + x 1 * u) - ((u + conj (x 1)) / (1 + x 1 * u) * (1 + x 1 * u)) * x 1 := by ring
        _ = 1 - x 1 * conj (x 1) := by rw [div_mul_cancel₀ _ hden_u]; ring
    rw [div_eq_iff hden_ω]; exact mul_right_cancel₀ hden_u (by rw [h1, mul_assoc, h2]; ring)
  have hid := congrArg norm
    (moebius_tetrablock_identity (x₁ := x 0) (x₂ := x 1) (x₃ := x 2) hden_ω)
  rw [hz_eq, hu_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1x1.le] at hid
  nlinarith [hω_all ω hω_norm]

/-- Linear-fractional characterization of `tetrablock` on $\overline{\mathbb{D}}$. -/
theorem mem_tetrablock_iff_forall_closedUnitDisc {x : Fin 3 → ℂ} :
    x ∈ tetrablock ↔ ‖x 1‖ < 1 ∧ ∀ ω : ℂ, ‖ω‖ ≤ 1 → ‖(x 0 - ω * x 2) / (1 - ω * x 1)‖ < 1 :=
  ⟨fun hx ↦ norm_leftInv₁_lt_one_of_snd (mem_tetrablock_iff_snd.mp hx),
    fun ⟨hx1, hω⟩ ↦ mem_tetrablock_iff_forall_unitCircle.mpr ⟨hx1, fun ω hω1 ↦ hω ω hω1.le⟩⟩

/-- Symmetric closed-disc linear-fractional characterization of `tetrablock`. -/
theorem mem_tetrablock_iff_forall_closedUnitDisc_fst {x : Fin 3 → ℂ} :
    x ∈ tetrablock ↔ ‖x 0‖ < 1 ∧ ∀ ω : ℂ, ‖ω‖ ≤ 1 → ‖(x 1 - ω * x 2) / (1 - ω * x 0)‖ < 1 := by
  rw [← swap_mem_tetrablock_iff, mem_tetrablock_iff_forall_closedUnitDisc]; simp

/-- The origin belongs to `tetrablock`. -/
theorem zero_mem_tetrablock : (0 : Fin 3 → ℂ) ∈ tetrablock := by
  rw [mem_tetrablock_iff_snd]; norm_num

/-- Every coordinate of $x \in \mathbb{E}$ has modulus strictly less than $1$. -/
theorem norm_lt_one_of_mem_tetrablock {x : Fin 3 → ℂ} (hx : x ∈ tetrablock) :
    ‖x 0‖ < 1 ∧ ‖x 1‖ < 1 ∧ ‖x 2‖ < 1 :=
  ⟨(mem_tetrablock_iff_forall_closedUnitDisc_fst.mp hx).1,
    (norm_last_lt_one_of_snd (mem_tetrablock_iff_snd.mp hx)).1,
    (norm_last_lt_one_of_snd (mem_tetrablock_iff_snd.mp hx)).2⟩

/-- `tetrablock` is contained in the open unit tridisc `ball (0 : Fin 3 → ℂ) 1`. -/
theorem tetrablock_subset_ball : tetrablock ⊆ ball (0 : Fin 3 → ℂ) 1 := fun x hx ↦ by
  obtain ⟨h0, h1, h2⟩ := norm_lt_one_of_mem_tetrablock hx
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]; intro i; fin_cases i <;> assumption

/-- `tetrablock` is open in `Fin 3 → ℂ`. -/
theorem isOpen_tetrablock : IsOpen tetrablock := by
  rw [show tetrablock = {x : Fin 3 → ℂ | ‖x 0 - conj (x 1) * x 2‖ + ‖x 0 * x 1 - x 2‖ <
    1 - ‖x 1‖ ^ 2} from Set.ext fun _ ↦ mem_tetrablock_iff_snd]
  exact isOpen_lt (by fun_prop) (by fun_prop)

/-- `tetrablock` is bounded in `Fin 3 → ℂ`. -/
theorem isBounded_tetrablock : Bornology.IsBounded tetrablock :=
  (isBounded_ball (x := (0 : Fin 3 → ℂ)) (r := 1)).subset tetrablock_subset_ball

/-- Radial scaling by $t \in [0, 1]$ preserves `tetrablock`. -/
theorem smul_mem_tetrablock {x : Fin 3 → ℂ} (hx : x ∈ tetrablock) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : t • x ∈ tetrablock := by
  rcases ht with ⟨ht0, ht1⟩; rcases ht0.eq_or_lt with rfl | ht_pos
  · simpa using zero_mem_tetrablock
  · obtain ⟨hx1, hω⟩ := mem_tetrablock_iff_forall_unitCircle.mp hx
    rw [mem_tetrablock_iff_forall_unitCircle]
    refine ⟨?_, fun ω hω1 ↦ ?_⟩
    · simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ht0]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans_lt hx1
    · simp only [Pi.smul_apply, Complex.real_smul]
      have hden_x : 0 < ‖1 - ω * x 1‖ := norm_pos_iff.mpr fun h0 ↦ by
        have h1 : ‖ω * x 1‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
        rw [norm_mul, hω1, one_mul] at h1; linarith
      have hlt_x : ‖x 0 - ω * x 2‖ < ‖1 - ω * x 1‖ := by
        have h := hω ω hω1; rwa [norm_div, div_lt_one hden_x] at h
      have hre_pos : 0 < (1 - ω * x 1).re := by
        have hle := Complex.re_le_norm (ω * x 1)
        rw [norm_mul, hω1, one_mul] at hle; rw [Complex.sub_re, Complex.one_re]; linarith
      have hden_t_sq : ‖1 - ω * ((t : ℂ) * x 1)‖ ^ 2 =
          (1 - t) ^ 2 + 2 * t * (1 - t) * (1 - ω * x 1).re + t ^ 2 * ‖1 - ω * x 1‖ ^ 2 := by
        rw [show (1 : ℂ) - ω * ((t : ℂ) * x 1) = ((1 - t : ℝ) : ℂ) + (t : ℂ) * (1 - ω * x 1) by
          push_cast; ring]
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
          Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      have hnum_t_sq :
          ‖(t : ℂ) * x 0 - ω * ((t : ℂ) * x 2)‖ ^ 2 = t ^ 2 * ‖x 0 - ω * x 2‖ ^ 2 := by
        rw [show (t : ℂ) * x 0 - ω * ((t : ℂ) * x 2) = (t : ℂ) * (x 0 - ω * x 2) by ring,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0, mul_pow]
      have hsq_lt : ‖(t : ℂ) * x 0 - ω * ((t : ℂ) * x 2)‖ ^ 2 < ‖1 - ω * ((t : ℂ) * x 1)‖ ^ 2 := by
        rw [hnum_t_sq, hden_t_sq]
        have hmid := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two ht0) (sub_nonneg.mpr ht1))
          hre_pos.le
        have htsq := mul_lt_mul_of_pos_left (by nlinarith [norm_nonneg (x 0 - ω * x 2)] :
          ‖x 0 - ω * x 2‖ ^ 2 < ‖1 - ω * x 1‖ ^ 2) (sq_pos_of_pos ht_pos)
        nlinarith [sq_nonneg (1 - t)]
      have hden_t_pos : 0 < ‖1 - ω * ((t : ℂ) * x 1)‖ := by
        by_contra hle; push Not at hle
        rw [le_antisymm hle (norm_nonneg _), zero_pow two_ne_zero] at hsq_lt
        nlinarith [sq_nonneg ‖(t : ℂ) * x 0 - ω * ((t : ℂ) * x 2)‖]
      rw [norm_div, div_lt_one hden_t_pos]
      nlinarith [norm_nonneg ((t : ℂ) * x 0 - ω * ((t : ℂ) * x 2))]

/-- The tetrablock $\mathbb{E}$ is star-convex (starlike) with respect to the origin. -/
theorem starConvex_tetrablock : StarConvex ℝ 0 tetrablock :=
  starConvex_zero_iff.mpr fun _ hx _ ht0 ht1 ↦ smul_mem_tetrablock hx ⟨ht0, ht1⟩

/-- $(1, 1, 2)$-quasibalanced scaling of `tetrablock`. -/
theorem quasibalanced_mem_tetrablock {x : Fin 3 → ℂ} (hx : x ∈ tetrablock) {c : ℂ}
    (hc : ‖c‖ ≤ 1) : ![c * x 0, c * x 1, c ^ 2 * x 2] ∈ tetrablock := by
  rw [tetrablock_def] at hx ⊢; rcases hx with ⟨a, ha, rfl⟩
  refine ⟨c • a, balanced_symmMatrixTwoBall c hc ⟨a, ha, rfl⟩, ?_⟩
  rw [tetrablockMap_def, tetrablockMap_def]; exact fin3_eq (by simp) (by simp) (by simp; ring)

private noncomputable def coordCLM (i : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (LinearMap.proj i)
@[simp] private lemma coordCLM_apply (i : Fin 3) (x : Fin 3 → ℂ) : coordCLM i x = x i := rfl

private noncomputable def tetrablockMapFDeriv (a : Fin 3 → ℂ) : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ match i with
    | 0 => coordCLM 0 | 1 => coordCLM 2
    | 2 => a 2 • coordCLM 0 + a 0 • coordCLM 2 - (2 * a 1) • coordCLM 1

private lemma hasFDerivAt_tetrablockMap (a : Fin 3 → ℂ) :
    HasFDerivAt tetrablockMap (tetrablockMapFDeriv a) a := by
  change HasFDerivAt (fun x i ↦ tetrablockMap x i) (tetrablockMapFDeriv a) a
  rw [tetrablockMapFDeriv, hasFDerivAt_pi]; intro i; fin_cases i
  · change HasFDerivAt (fun x : Fin 3 → ℂ ↦ tetrablockMap x 0) (coordCLM 0) a
    rw [show (fun x : Fin 3 → ℂ ↦ tetrablockMap x 0) = coordCLM 0 by
      ext x; rw [tetrablockMap_def]; rfl]; exact (coordCLM 0).hasFDerivAt
  · change HasFDerivAt (fun x : Fin 3 → ℂ ↦ tetrablockMap x 1) (coordCLM 2) a
    rw [show (fun x : Fin 3 → ℂ ↦ tetrablockMap x 1) = coordCLM 2 by
      ext x; rw [tetrablockMap_def]; rfl]; exact (coordCLM 2).hasFDerivAt
  · change HasFDerivAt (fun x : Fin 3 → ℂ ↦ tetrablockMap x 2)
      (a 2 • coordCLM 0 + a 0 • coordCLM 2 - (2 * a 1) • coordCLM 1) a
    have hsub := ((coordCLM 0).hasFDerivAt.mul (coordCLM 2).hasFDerivAt).sub
      ((coordCLM 1).hasFDerivAt.mul (coordCLM 1).hasFDerivAt (x := a))
    rw [show (fun x : Fin 3 → ℂ ↦ tetrablockMap x 2) =
      ((fun x ↦ coordCLM 0 x * coordCLM 2 x) - fun x ↦ coordCLM 1 x * coordCLM 1 x) by
        ext x; rw [tetrablockMap_def]; simp [sq]]
    refine hsub.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [sub_apply, add_apply, smul_apply, coordCLM_apply, smul_eq_mul]; ring

/-- `tetrablockMap` is complex differentiable on `Fin 3 → ℂ`. -/
theorem differentiable_tetrablockMap : Differentiable ℂ tetrablockMap :=
  fun a ↦ (hasFDerivAt_tetrablockMap a).differentiableAt

/-- `tetrablock` is connected. -/
theorem isConnected_tetrablock : IsConnected tetrablock := by
  rw [tetrablock_def]
  exact isConnected_symmMatrixTwoBall.image _ differentiable_tetrablockMap.continuous.continuousOn

/-- `royalVariety` is contained in `tetrablock`. -/
theorem royalVariety_subset_tetrablock : royalVariety ⊆ tetrablock := fun x hx ↦ by
  obtain ⟨hx0, hx1, hx2⟩ := mem_royalVariety_iff.mp hx
  rw [mem_tetrablock_iff_snd, hx2, sub_self, norm_zero, add_zero,
    show x 0 - conj (x 1) * (x 0 * x 1) = x 0 * ((1 - ‖x 1‖ ^ 2 : ℝ) : ℂ) by
      rw [Complex.ofReal_sub, Complex.ofReal_one, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      ring,
    norm_mul, Complex.norm_real]
  have hpos : 0 < 1 - ‖x 1‖ ^ 2 := by nlinarith [sq_lt_one_iff₀ (norm_nonneg (x 1)) |>.mpr hx1]
  rw [Real.norm_of_nonneg hpos.le]; nlinarith

/-- Exact preimage saturation `tetrablockMap ⁻¹' tetrablock = symmMatrixTwoBall`. -/
theorem preimage_tetrablockMap_tetrablock :
    tetrablockMap ⁻¹' tetrablock = symmMatrixTwoBall := by
  ext a; rw [mem_preimage]; refine ⟨fun h ↦ ?_, fun ha ↦ by rw [tetrablock_def]; exact ⟨a, ha, rfl⟩⟩
  rw [tetrablock_def] at h; rcases h with ⟨b, hb, hba⟩
  rw [tetrablockMap_def, tetrablockMap_def] at hba
  have h0 : b 0 = a 0 := by simpa using congrFun hba 0
  have h2 : b 2 = a 2 := by simpa using congrFun hba 1
  have hdet : b 0 * b 2 - b 1 ^ 2 = a 0 * a 2 - a 1 ^ 2 := by simpa using congrFun hba 2
  have hb1_sq : b 1 ^ 2 = a 1 ^ 2 := by linear_combination h0 * b 2 + a 0 * h2 - hdet
  have hb1_norm : ‖b 1‖ ^ 2 = ‖a 1‖ ^ 2 := by simpa [norm_pow] using congrArg norm hb1_sq
  rw [mem_symmMatrixTwoBall_iff_ineq] at hb ⊢
  rwa [← hdet, ← h0, ← h2, ← hb1_norm]

/-- The critical set $\mathcal{J}(\Lambda)$ of `tetrablockMap` on $R_{III}(2)$ is
`{a ∈ symmMatrixTwoBall | a 1 = 0}`. -/
theorem criticalSet_tetrablockMap :
    criticalSet symmMatrixTwoBall tetrablockMap = {a ∈ symmMatrixTwoBall | a 1 = 0} := by
  ext a; rw [mem_criticalSet_iff, Set.mem_ofPred_eq, (hasFDerivAt_tetrablockMap a).fderiv]
  refine ⟨fun ⟨ha, hni⟩ ↦ ⟨ha, ?_⟩, fun ⟨ha, ha1⟩ ↦ ⟨ha, fun ⟨e, he⟩ ↦ ?_⟩⟩
  · by_contra ha1; apply hni
    let g : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) := LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ ![w 0, (a 2 * w 0 + a 0 * w 1 - w 2) / (2 * a 1), w 1]
        map_add' := fun u v ↦ fin3_eq (by simp) (by simp; ring) (by simp)
        map_smul' := fun c u ↦ fin3_eq (by simp) (by simp; ring) (by simp) }
    have h2a1 : 2 * a 1 ≠ 0 := mul_ne_zero two_ne_zero ha1
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := g) ?_ ?_
    · refine ContinuousLinearMap.ext fun v ↦ fin3_eq (by simp [tetrablockMapFDeriv, g])
        (by simp [tetrablockMapFDeriv, g]) ?_
      change a 2 * v 0 + a 0 * v 1 - 2 * a 1 * ((a 2 * v 0 + a 0 * v 1 - v 2) / (2 * a 1)) = v 2
      rw [mul_div_cancel₀ _ h2a1]; ring
    · refine ContinuousLinearMap.ext fun v ↦ fin3_eq (by simp [tetrablockMapFDeriv, g]) ?_
        (by simp [tetrablockMapFDeriv, g])
      change (a 2 * v 0 + a 0 * v 2 - (a 2 * v 0 + a 0 * v 2 - 2 * a 1 * v 1)) / (2 * a 1) = v 1
      rw [show a 2 * v 0 + a 0 * v 2 - (a 2 * v 0 + a 0 * v 2 - 2 * a 1 * v 1) = (2 * a 1) * v 1 by
        ring, mul_div_cancel_left₀ _ h2a1]
  · have heval : e (![0, 1, 0] : Fin 3 → ℂ) = e 0 := by
      change (e : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) ![0, 1, 0] =
        (e : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) 0
      rw [he, map_zero]
      exact fin3_eq (by simp [tetrablockMapFDeriv, ha1]) (by simp [tetrablockMapFDeriv, ha1])
        (by simp [tetrablockMapFDeriv, ha1])
    exact (one_ne_zero (α := ℂ)) (by simpa using congrFun (e.injective heval) 1)

/-- The critical locus $\Lambda(\mathcal{J}(\Lambda))$ equals `royalVariety`. -/
theorem criticalLocus_tetrablockMap :
    criticalLocus symmMatrixTwoBall tetrablockMap = royalVariety := by
  rw [criticalLocus_def, criticalSet_tetrablockMap]
  ext x; simp only [mem_image, Set.mem_ofPred_eq, ← mem_symmMatrixDiagSlice_iff,
    mem_symmMatrixDiagSlice_iff_norm_lt_one, mem_royalVariety_iff]
  refine ⟨fun ⟨a, ⟨ha0, ha1, ha2⟩, e⟩ ↦ e ▸ by rw [tetrablockMap_def]; simp [ha0, ha1, ha2],
    fun ⟨hx0, hx1, hx2⟩ ↦ ⟨![x 0, 0, x 1], ⟨by simpa using hx0, rfl, by simpa using hx1⟩, ?_⟩⟩
  rw [tetrablockMap_def]; exact fin3_eq (by simp) (by simp) (by simp [hx2])

/-- `tetrablockMap` restricts to a proper holomorphic map of multiplicity $2$ from
`symmMatrixTwoBall` onto `tetrablock`. -/
theorem isProperHolomorphicMultiplicity_tetrablockMap :
    IsProperHolomorphicMultiplicity 2 symmMatrixTwoBall tetrablock tetrablockMap := by
  rw [isProperHolomorphicMultiplicity_def]
  refine ⟨by omega, isOpen_symmMatrixTwoBall, isConnected_symmMatrixTwoBall, isOpen_tetrablock,
    isConnected_tetrablock, differentiable_tetrablockMap.differentiableOn,
    by rw [tetrablock_def]; exact surjOn_image _ _, by rw [tetrablock_def]; exact mapsTo_image _ _,
    ?_, ?_, ?_, ?_⟩
  · intro K hK hKc
    rw [show symmMatrixTwoBall ∩ tetrablockMap ⁻¹' K = tetrablockMap ⁻¹' K from
      inter_eq_right.mpr (preimage_tetrablockMap_tetrablock ▸ preimage_mono hK)]
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Fin 3 → ℂ) 1)
      (hKc.isClosed.preimage differentiable_tetrablockMap.continuous) fun a ha ↦ ?_
    exact ball_subset_closedBall (symmMatrixTwoBall_subset_ball
      (preimage_tetrablockMap_tetrablock ▸ hK ha))
  · rw [criticalLocus_tetrablockMap]
    rw [show (Subtype.val ⁻¹' royalVariety : Set tetrablock) =
      {y : tetrablock | y.1 2 = y.1 0 * y.1 1} by
        ext ⟨x, hx⟩; obtain ⟨hx0, hx1, -⟩ := norm_lt_one_of_mem_tetrablock hx
        simp [mem_royalVariety_iff, hx0, hx1]]
    exact isClosed_eq ((continuous_apply 2).comp continuous_subtype_val)
      (((continuous_apply 0).comp continuous_subtype_val).mul
        ((continuous_apply 1).comp continuous_subtype_val))
  · rw [criticalLocus_tetrablockMap]
    exact ⟨![0, 0, -(1 / 4 : ℂ)], by rw [mem_tetrablock_iff_snd]; norm_num,
      by rw [mem_royalVariety_iff]; norm_num⟩
  · rw [criticalLocus_tetrablockMap]; intro w ⟨hw_tet, hw_nroy⟩
    have hw_ne : w 0 * w 1 - w 2 ≠ 0 := fun h0 ↦ hw_nroy (mem_royalVariety_iff.mpr
      ⟨(norm_lt_one_of_mem_tetrablock hw_tet).1, (norm_lt_one_of_mem_tetrablock hw_tet).2.1,
        (sub_eq_zero.mp h0).symm⟩)
    let s : ℂ := Complex.sqrt (w 0 * w 1 - w 2)
    have hs_sq : s ^ 2 = w 0 * w 1 - w 2 := Complex.sq_sqrt _
    have hs_ne : s ≠ 0 := fun h0 ↦ hw_ne (by rw [← hs_sq, h0, zero_pow two_ne_zero])
    have hpair_ne : (![w 0, s, w 1] : Fin 3 → ℂ) ≠ ![w 0, -s, w 1] := fun heq ↦ by
      have h1eq : s = -s := by simpa using congrFun heq 1
      exact hs_ne ((mul_eq_zero.mp (show (2 : ℂ) * s = 0 by linear_combination h1eq)).resolve_left
        two_ne_zero)
    have hset : symmMatrixTwoBall ∩ tetrablockMap ⁻¹' {w} = {![w 0, s, w 1], ![w 0, -s, w 1]} := by
      ext a; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_insert_iff]
      refine ⟨fun ⟨_, haw⟩ ↦ ?_, ?_⟩
      · rw [tetrablockMap_def] at haw
        have ha0 : a 0 = w 0 := by simpa using congrFun haw 0
        have ha2 : a 2 = w 1 := by simpa using congrFun haw 1
        have hadet : a 0 * a 2 - a 1 ^ 2 = w 2 := by simpa using congrFun haw 2
        have ha1_sq : a 1 ^ 2 = s ^ 2 := by
          rw [hs_sq]; linear_combination ha0 * w 1 + a 0 * ha2 - hadet
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha1_sq with ha1 | ha1
        · exact Or.inl (fin3_eq ha0 ha1 ha2)
        · exact Or.inr (fin3_eq ha0 ha1 ha2)
      · have hmem (t : ℂ) (ht : t ^ 2 = w 0 * w 1 - w 2) :
            tetrablockMap ![w 0, t, w 1] = w := by
          rw [tetrablockMap_def]; exact fin3_eq (by simp) (by simp) (by simp [ht])
        rintro (rfl | rfl)
        · exact ⟨by rw [← preimage_tetrablockMap_tetrablock, mem_preimage, hmem s hs_sq]
                    exact hw_tet, hmem s hs_sq⟩
        · have hms := hmem (-s) (by simpa using hs_sq)
          exact ⟨by rw [← preimage_tetrablockMap_tetrablock, mem_preimage, hms]; exact hw_tet, hms⟩
    rw [hset, Set.ncard_pair hpair_ne]

end BasicGeometry

/-! ### 2. Bassanelli Off-Diagonal Automorphisms and Retracts Omitting $\mathcal{J}(\Lambda)$ -/

section BassanelliAutomorphisms

private lemma toMatrixTwo_symmMatrixEmbed (a : Fin 3 → ℂ) :
    Complex.toMatrixTwo (symmMatrixEmbed a) = Matrix.of ![![a 0, a 1], ![a 1, a 2]] := by
  rw [symmMatrixEmbed_def, Complex.toMatrixTwo_toMatrixTwo_symm]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma posHermSqrt2_diag_pos {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) :
    Complex.posHermSqrt2 (Matrix.of ![![(p₀ : ℂ), 0], ![0, (p₁ : ℂ)]]) =
      Matrix.of ![![(Real.sqrt p₀ : ℂ), 0], ![0, (Real.sqrt p₁ : ℂ)]] := by
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(p₀ : ℂ), 0], ![0, (p₁ : ℂ)]]
  let s₀ := Real.sqrt p₀; let s₁ := Real.sqrt p₁
  have hs₀ : 0 < s₀ := Real.sqrt_pos.mpr hp₀; have hs₁ : 0 < s₁ := Real.sqrt_pos.mpr hp₁
  have hs₀_sq : s₀ ^ 2 = p₀ := Real.sq_sqrt hp₀.le; have hs₁_sq : s₁ ^ 2 = p₁ := Real.sq_sqrt hp₁.le
  have htr : P.trace.re = s₀ ^ 2 + s₁ ^ 2 := by simp [P, Matrix.trace_fin_two, hs₀_sq, hs₁_sq]
  have hdet_re : P.det.re = (s₀ * s₁) ^ 2 := by
    rw [show (s₀ * s₁) ^ 2 = p₀ * p₁ by rw [mul_pow, hs₀_sq, hs₁_sq]]; simp [P, Matrix.det_fin_two]
  have hsqrt_det : Real.sqrt P.det.re = s₀ * s₁ := by
    rw [hdet_re, Real.sqrt_sq (mul_pos hs₀ hs₁).le]
  have hsqrt_tr : Real.sqrt (P.trace.re + 2 * Real.sqrt P.det.re) = s₀ + s₁ := by
    rw [htr, hsqrt_det, show s₀ ^ 2 + s₁ ^ 2 + 2 * (s₀ * s₁) = (s₀ + s₁) ^ 2 by ring,
      Real.sqrt_sq (add_pos hs₀ hs₁).le]
  have hsum_ne : (s₀ : ℂ) + (s₁ : ℂ) ≠ 0 := by exact_mod_cast (add_pos hs₀ hs₁).ne'
  change Complex.posHermSqrt2 P = Matrix.of ![![(s₀ : ℂ), 0], ![0, (s₁ : ℂ)]]
  rw [Complex.posHermSqrt2_def, hsqrt_tr, hsqrt_det]
  have hp₀_eq : (p₀ : ℂ) = (s₀ : ℂ) ^ 2 := by exact_mod_cast hs₀_sq.symm
  have hp₁_eq : (p₁ : ℂ) = (s₁ : ℂ) ^ 2 := by exact_mod_cast hs₁_sq.symm
  ext i j; fin_cases i <;> fin_cases j
  · suffices ((s₀ : ℂ) + s₁)⁻¹ * s₀ ^ 2 + ((s₀ : ℂ) + s₁)⁻¹ * (s₀ * s₁) = s₀ by
      simpa [P, Complex.real_smul, hp₀_eq]
    rw [← mul_add, show (s₀ : ℂ) ^ 2 + s₀ * s₁ = (s₀ + s₁) * s₀ by ring, ← mul_assoc,
      inv_mul_cancel₀ hsum_ne, one_mul]
  · simp [P]
  · simp [P]
  · suffices ((s₀ : ℂ) + s₁)⁻¹ * s₁ ^ 2 + ((s₀ : ℂ) + s₁)⁻¹ * (s₀ * s₁) = s₁ by
      simpa [P, Complex.real_smul, hp₁_eq]
    rw [← mul_add, show (s₁ : ℂ) ^ 2 + s₀ * s₁ = (s₀ + s₁) * s₁ by ring, ← mul_assoc,
      inv_mul_cancel₀ hsum_ne, one_mul]

private lemma diag_two_inv {c₀ c₁ : ℂ} (h₀ : c₀ ≠ 0) (h₁ : c₁ ≠ 0) :
    (Matrix.of ![![c₀, 0], ![0, c₁]] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
      Matrix.of ![![c₀⁻¹, 0], ![0, c₁⁻¹]] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [h₀, h₁]

/-- Matrix form $\Psi_w(A) = (A - B_w)(I_2 - B_{\overline{w}} A)^{-1}$ of Bassanelli's
off-diagonal Möbius automorphism of $R_{III}(2)$. -/
noncomputable def bassanelliMatrix (w : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (A - Matrix.of ![![0, w], ![w, 0]]) * (1 - Matrix.of ![![0, conj w], ![conj w, 0]] * A)⁻¹

/-- Definitional unfolding of `bassanelliMatrix`. -/
lemma bassanelliMatrix_def (w : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    bassanelliMatrix w A =
      (A - Matrix.of ![![0, w], ![w, 0]]) * (1 - Matrix.of ![![0, conj w], ![conj w, 0]] * A)⁻¹ :=
  rfl

/-- Coordinate form of Bassanelli's automorphism $\Psi_w$ on $R_{III}(2) \subseteq \mathbb{C}^3$. -/
noncomputable def bassanelliAut (w : ℂ) (a : Fin 3 → ℂ) : Fin 3 → ℂ :=
  let M := bassanelliMatrix w (Complex.toMatrixTwo (symmMatrixEmbed a))
  ![M 0 0, M 0 1, M 1 1]

/-- Definitional unfolding of `bassanelliAut`. -/
lemma bassanelliAut_def (w : ℂ) (a : Fin 3 → ℂ) :
    bassanelliAut w a =
      ![bassanelliMatrix w (Complex.toMatrixTwo (symmMatrixEmbed a)) 0 0,
        bassanelliMatrix w (Complex.toMatrixTwo (symmMatrixEmbed a)) 0 1,
        bassanelliMatrix w (Complex.toMatrixTwo (symmMatrixEmbed a)) 1 1] := rfl

private lemma offDiag_mem_symmMatrixTwoBall {w : ℂ} (hw : ‖w‖ < 1) :
    ![0, w, 0] ∈ symmMatrixTwoBall := by
  rw [mem_symmMatrixTwoBall_iff_ineq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add, add_zero, mul_zero, zero_sub, norm_neg, norm_pow]
  have hw2 : ‖w‖ ^ 2 < 1 := sq_lt_one_iff₀ (norm_nonneg w) |>.mpr hw
  exact ⟨by linarith, by nlinarith [sq_pos_of_pos (sub_pos.mpr hw2)]⟩

private lemma bassanelli_denom_eq (w : ℂ) (a : Fin 3 → ℂ) :
    (1 - (Complex.toMatrixTwo (symmMatrixEmbed ![0, w, 0]))ᴴ *
        Complex.toMatrixTwo (symmMatrixEmbed a)).det =
      (1 - conj w * a 1) ^ 2 - conj w ^ 2 * a 0 * a 2 := by
  rw [toMatrixTwo_symmMatrixEmbed, toMatrixTwo_symmMatrixEmbed, Matrix.det_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

private lemma bassanelli_denom_ne_zero {w : ℂ} (hw : ‖w‖ < 1) {a : Fin 3 → ℂ}
    (ha : a ∈ symmMatrixTwoBall) : (1 - conj w * a 1) ^ 2 - conj w ^ 2 * a 0 * a 2 ≠ 0 := by
  rw [← bassanelli_denom_eq]
  exact Complex.slitPlane_ne_zero (Complex.det_one_sub_conjTranspose_mul_mem_slitPlane
    (mem_symmMatrixTwoBall_iff.mp (offDiag_mem_symmMatrixTwoBall hw))
    (mem_symmMatrixTwoBall_iff.mp ha))

private lemma bassanelliMatrix_eq_neg_mobius {w : ℂ} (hw : ‖w‖ < 1)
    (Z : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    bassanelliMatrix w (Complex.toMatrixTwo Z) =
      -Complex.toMatrixTwo (Complex.matrixTwoMobius (symmMatrixEmbed ![0, w, 0]) Z) := by
  let B := Complex.toMatrixTwo (symmMatrixEmbed ![0, w, 0])
  have hB : B = Matrix.of ![![0, w], ![w, 0]] := toMatrixTwo_symmMatrixEmbed ![0, w, 0]
  have hBH : Bᴴ = Matrix.of ![![0, conj w], ![conj w, 0]] := by
    rw [hB]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hp : 0 < 1 - ‖w‖ ^ 2 := sub_pos.mpr (sq_lt_one_iff₀ (norm_nonneg w) |>.mpr hw)
  have hP1 : 1 - B * Bᴴ = Matrix.of ![![((1 - ‖w‖ ^ 2 : ℝ) : ℂ), 0],
      ![0, ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)]] := by
    ext i j; rw [hBH, hB]; fin_cases i <;> fin_cases j <;>
      simp [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have hP2 : 1 - Bᴴ * B = Matrix.of ![![((1 - ‖w‖ ^ 2 : ℝ) : ℂ), 0],
      ![0, ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)]] := by
    ext i j; rw [hBH, hB]; fin_cases i <;> fin_cases j <;>
      simp [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
  let s : ℂ := (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ)
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  have hDL : Complex.posHermSqrt2 (1 - B * Bᴴ) = s • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hP1, posHermSqrt2_diag_pos hp hp]; ext i j; fin_cases i <;> fin_cases j <;> simp [s]
  have hDR : Complex.posHermSqrt2 (1 - Bᴴ * B) = s • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hP2, posHermSqrt2_diag_pos hp hp]; ext i j; fin_cases i <;> fin_cases j <;> simp [s]
  have hDLinv : (s • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ = s⁻¹ • 1 := by
    rw [show (s • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = Matrix.of ![![s, 0], ![0, s]] by
      ext i j; fin_cases i <;> fin_cases j <;> simp, diag_two_inv hs_ne hs_ne]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [Complex.matrixTwoMobius_def, Complex.toMatrixTwo_toMatrixTwo_symm,
    show Complex.toMatrixTwo (symmMatrixEmbed ![0, w, 0]) = B from rfl, hDL, hDR, hDLinv,
    bassanelliMatrix_def, ← hB, ← hBH]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  rw [mul_inv_cancel₀ hs_ne, one_smul, ← Matrix.neg_mul, neg_sub]

private lemma bassanelliMatrix_symm_eq {w : ℂ} (hw : ‖w‖ < 1) {a : Fin 3 → ℂ}
    (ha : a ∈ symmMatrixTwoBall) :
    let d := (1 - conj w * a 1) ^ 2 - conj w ^ 2 * a 0 * a 2
    bassanelliMatrix w (Complex.toMatrixTwo (symmMatrixEmbed a)) =
      d⁻¹ • Matrix.of ![![((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * a 0,
          (a 1 - w) * (1 - conj w * a 1) + conj w * a 0 * a 2],
        ![(a 1 - w) * (1 - conj w * a 1) + conj w * a 0 * a 2,
          ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * a 2]] := by
  let A := Complex.toMatrixTwo (symmMatrixEmbed a)
  let Q : Matrix (Fin 2) (Fin 2) ℂ := 1 - Matrix.of ![![0, conj w], ![conj w, 0]] * A
  have hA : A = Matrix.of ![![a 0, a 1], ![a 1, a 2]] := toMatrixTwo_symmMatrixEmbed a
  have hQ : Q = Matrix.of ![![1 - conj w * a 1, -conj w * a 2],
      ![-conj w * a 0, 1 - conj w * a 1]] := by
    dsimp only [Q]; rw [hA]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hd_eq : Q.det = (1 - conj w * a 1) ^ 2 - conj w ^ 2 * a 0 * a 2 := by
    rw [hQ, Matrix.det_fin_two]; simp; ring
  have hd_ne : Q.det ≠ 0 := hd_eq ▸ bassanelli_denom_ne_zero hw ha
  have hQadj : Q.adjugate = Matrix.of ![![1 - conj w * a 1, conj w * a 2],
      ![conj w * a 0, 1 - conj w * a 1]] := by
    rw [hQ, Matrix.adjugate_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hinv : Q⁻¹ = Q.det⁻¹ • Q.adjugate := Matrix.inv_eq_right_inv
    (by rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hd_ne, one_smul])
  have h1w : conj w * w = (‖w‖ : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  intro d
  rw [show Complex.toMatrixTwo (symmMatrixEmbed a) = A from rfl, bassanelliMatrix_def,
    show 1 - Matrix.of ![![0, conj w], ![conj w, 0]] * A = Q from rfl, hinv, Matrix.mul_smul,
    hd_eq]
  congr 1; rw [hA, hQadj]; ext i j; fin_cases i <;> fin_cases j
  · simp; linear_combination -(a 0) * h1w
  · simp; ring
  · simp; ring
  · simp; linear_combination -(a 2) * h1w

/-- Explicit rational coordinate formula for `bassanelliAut w a` on $R_{III}(2)$. -/
theorem bassanelliAut_eq_rational {w : ℂ} (hw : ‖w‖ < 1) {a : Fin 3 → ℂ}
    (ha : a ∈ symmMatrixTwoBall) :
    let d := (1 - conj w * a 1) ^ 2 - conj w ^ 2 * a 0 * a 2
    bassanelliAut w a =
      ![((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * a 0 / d,
        ((a 1 - w) * (1 - conj w * a 1) + conj w * a 0 * a 2) / d,
        ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * a 2 / d] := by
  intro d; rw [bassanelliAut_def, bassanelliMatrix_symm_eq hw ha]
  exact fin3_eq (by simp [d, div_eq_inv_mul]) (by simp [d, div_eq_inv_mul])
    (by simp [d, div_eq_inv_mul])

private lemma symmMatrixEmbed_bassanelliAut {w : ℂ} (hw : ‖w‖ < 1) {a : Fin 3 → ℂ}
    (ha : a ∈ symmMatrixTwoBall) :
    symmMatrixEmbed (bassanelliAut w a) =
      -Complex.matrixTwoMobius (symmMatrixEmbed ![0, w, 0]) (symmMatrixEmbed a) := by
  have hsym : bassanelliMatrix w (Complex.toMatrixTwo (symmMatrixEmbed a)) 1 0 =
      bassanelliMatrix w (Complex.toMatrixTwo (symmMatrixEmbed a)) 0 1 := by
    rw [bassanelliMatrix_symm_eq hw ha]; simp
  apply Complex.toMatrixTwo.injective
  rw [map_neg, ← bassanelliMatrix_eq_neg_mobius hw, toMatrixTwo_symmMatrixEmbed, bassanelliAut_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp [hsym]

/-- For $\|w\| < 1$, `bassanelliAut w` maps `symmMatrixTwoBall` into itself. -/
theorem mapsTo_bassanelliAut {w : ℂ} (hw : ‖w‖ < 1) :
    MapsTo (bassanelliAut w) symmMatrixTwoBall symmMatrixTwoBall := fun a ha ↦ by
  rw [mem_symmMatrixTwoBall_iff, symmMatrixEmbed_bassanelliAut hw ha,
    show -Complex.matrixTwoMobius (symmMatrixEmbed ![0, w, 0]) (symmMatrixEmbed a) =
      (-1 : ℂ) • Complex.matrixTwoMobius (symmMatrixEmbed ![0, w, 0]) (symmMatrixEmbed a) by simp]
  exact Complex.balanced_matrixTwoBall (-1) (by simp)
    ⟨_, Complex.mapsTo_matrixTwoMobius
      (mem_symmMatrixTwoBall_iff.mp (offDiag_mem_symmMatrixTwoBall hw))
      (mem_symmMatrixTwoBall_iff.mp ha), rfl⟩

/-- `bassanelliAut (-w)` is the inverse of `bassanelliAut w` on `symmMatrixTwoBall`. -/
@[simp] theorem bassanelliAut_neg_apply {w : ℂ} (hw : ‖w‖ < 1) {a : Fin 3 → ℂ}
    (ha : a ∈ symmMatrixTwoBall) : bassanelliAut (-w) (bassanelliAut w a) = a := by
  apply symmMatrixEmbed_injective
  have hw_neg : ‖-w‖ < 1 := by simpa using hw
  have hBw_neg : symmMatrixEmbed ![0, -w, 0] = -symmMatrixEmbed ![0, w, 0] := by
    rw [← symmMatrixEmbedCLM_apply, ← symmMatrixEmbedCLM_apply, ← map_neg]
    exact congrArg symmMatrixEmbedCLM (fin3_eq (by simp) (by simp) (by simp))
  have hmob_neg (Z : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
      Complex.matrixTwoMobius (-symmMatrixEmbed ![0, w, 0]) (-Z) =
        -Complex.matrixTwoMobius (symmMatrixEmbed ![0, w, 0]) Z := by
    apply Complex.toMatrixTwo.injective
    have he1 := bassanelliMatrix_eq_neg_mobius hw_neg (-Z)
    have he2 := bassanelliMatrix_eq_neg_mobius hw Z
    rw [hBw_neg] at he1
    have hbm : bassanelliMatrix (-w) (Complex.toMatrixTwo (-Z)) =
        -bassanelliMatrix w (Complex.toMatrixTwo Z) := by
      rw [map_neg, bassanelliMatrix_def, bassanelliMatrix_def]
      have h1 : Matrix.of ![![0, conj (-w)], ![conj (-w), 0]] * -Complex.toMatrixTwo Z =
          Matrix.of ![![0, conj w], ![conj w, 0]] * Complex.toMatrixTwo Z := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      have h2 : -Complex.toMatrixTwo Z - Matrix.of ![![0, -w], ![-w, 0]] =
          -(Complex.toMatrixTwo Z - Matrix.of ![![0, w], ![w, 0]]) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
      rw [h1, h2, Matrix.neg_mul]
    rw [map_neg, ← neg_inj, ← he1, hbm, he2]
  rw [symmMatrixEmbed_bassanelliAut hw_neg (mapsTo_bassanelliAut hw ha),
    symmMatrixEmbed_bassanelliAut hw ha, hBw_neg, hmob_neg, neg_neg]
  exact Complex.matrixTwoMobius_matrixTwoMobius
    (mem_symmMatrixTwoBall_iff.mp (offDiag_mem_symmMatrixTwoBall hw))
    (mem_symmMatrixTwoBall_iff.mp ha)

/-- For $\|w\| < 1$, `bassanelliAut w` is complex-analytic on `symmMatrixTwoBall`. -/
theorem analyticOnNhd_bassanelliAut {w : ℂ} (hw : ‖w‖ < 1) :
    AnalyticOnNhd ℂ (bassanelliAut w) symmMatrixTwoBall := by
  let F : (Fin 3 → ℂ) → Fin 3 → ℂ := fun a ↦
    let d := (1 - conj w * a 1) ^ 2 - conj w ^ 2 * a 0 * a 2
    ![((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * a 0 / d,
      ((a 1 - w) * (1 - conj w * a 1) + conj w * a 0 * a 2) / d,
      ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * a 2 / d]
  have hF : AnalyticOnNhd ℂ F symmMatrixTwoBall := fun a ha ↦ by
    have ha0 := (coordCLM 0).analyticAt a; have ha1 := (coordCLM 1).analyticAt a
    have ha2 := (coordCLM 2).analyticAt a
    have hd : AnalyticAt ℂ (fun x : Fin 3 → ℂ ↦
        (1 - conj w * x 1) ^ 2 - conj w ^ 2 * x 0 * x 2) a :=
      ((analyticAt_const.sub (analyticAt_const.mul ha1)).pow 2).sub
        ((analyticAt_const.mul ha0).mul ha2)
    have hd_ne := bassanelli_denom_ne_zero hw ha
    rw [analyticAt_pi_iff]; intro i; fin_cases i
    · exact (analyticAt_const.mul ha0).div hd hd_ne
    · exact (((ha1.sub analyticAt_const).mul (analyticAt_const.sub (analyticAt_const.mul ha1))).add
        ((analyticAt_const.mul ha0).mul ha2)).div hd hd_ne
    · exact (analyticAt_const.mul ha2).div hd hd_ne
  intro a ha; refine (hF a ha).congr ?_
  filter_upwards [isOpen_symmMatrixTwoBall.mem_nhds ha] with b hb
  exact (bassanelliAut_eq_rational hw hb).symm

/-- For $\|w\| < 1$, `bassanelliAut w` is holomorphic on `symmMatrixTwoBall`. -/
theorem differentiableOn_bassanelliAut {w : ℂ} (hw : ‖w‖ < 1) :
    DifferentiableOn ℂ (bassanelliAut w) symmMatrixTwoBall :=
  fun a ha ↦ (analyticOnNhd_bassanelliAut hw a ha).differentiableAt.differentiableWithinAt

/-- For $\|w\| < 1$, `bassanelliAut w` is a biholomorphic automorphism of `symmMatrixTwoBall`. -/
theorem isBiholomorphicOn_bassanelliAut {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.IsBiholomorphicOn (bassanelliAut w) symmMatrixTwoBall symmMatrixTwoBall := by
  have hw_neg : ‖-w‖ < 1 := by simpa using hw
  exact Complex.IsBiholomorphicOn.of_inv (differentiableOn_bassanelliAut hw)
    (differentiableOn_bassanelliAut hw_neg) (mapsTo_bassanelliAut hw)
    (mapsTo_bassanelliAut hw_neg) (fun _ ha ↦ bassanelliAut_neg_apply hw ha)
    (fun a ha ↦ by simpa using bassanelliAut_neg_apply hw_neg ha)

private noncomputable def swap12CLE : (Fin 3 → ℂ) ≃L[ℂ] (Fin 3 → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun a ↦ ![a 0, a 2, a 1], invFun := fun a ↦ ![a 0, a 2, a 1]
      map_add' := fun a b ↦ fin3_eq (by simp) (by simp) (by simp)
      map_smul' := fun c a ↦ fin3_eq (by simp) (by simp) (by simp)
      left_inv := fun a ↦ fin3_eq (by simp) (by simp) (by simp)
      right_inv := fun a ↦ fin3_eq (by simp) (by simp) (by simp) }

/-- `symmMatrixDiagSlice` is a holomorphic retract of `symmMatrixTwoBall`. -/
theorem isHolomorphicRetract_symmMatrixDiagSlice :
    IsHolomorphicRetract symmMatrixTwoBall symmMatrixDiagSlice := by
  rw [isHolomorphicRetract_iff]
  let R : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ ![a 0, 0, a 2]
      map_add' := fun a b ↦ fin3_eq (by simp) (by simp) (by simp)
      map_smul' := fun c a ↦ fin3_eq (by simp) (by simp) (by simp) }
  have hmaps : MapsTo R symmMatrixTwoBall symmMatrixDiagSlice := fun a ha ↦ by
    obtain ⟨h0, -, h2⟩ := norm_lt_one_of_mem_symmMatrixTwoBall ha
    exact mem_symmMatrixDiagSlice_iff_norm_lt_one.mpr ⟨by simpa [R] using h0, rfl,
      by simpa [R] using h2⟩
  refine ⟨R, isHolomorphicRetraction_iff.mpr ⟨R.differentiable.differentiableOn,
    hmaps.mono_right (fun _ h ↦ h.1), fun a _ ↦ fin3_eq (by simp [R]) (by simp [R]) (by simp [R])⟩,
    Subset.antisymm (image_subset_iff.mpr hmaps) fun a ha ↦
      ⟨a, ha.1, fin3_eq (by simp [R]) (by simp [R, ha.2]) (by simp [R])⟩⟩

/-- For $\|w\| < 1$, `bassanelliAut w '' symmMatrixDiagSlice` is a holomorphic retract of
`symmMatrixTwoBall`. -/
theorem isHolomorphicRetract_image_bassanelliAut {w : ℂ} (hw : ‖w‖ < 1) :
    IsHolomorphicRetract symmMatrixTwoBall (bassanelliAut w '' symmMatrixDiagSlice) := by
  obtain ⟨R₀, hR₀, himg⟩ := isHolomorphicRetract_iff.mp isHolomorphicRetract_symmMatrixDiagSlice
  obtain ⟨hR₀_diff, hR₀_maps, hR₀_idem⟩ := isHolomorphicRetraction_iff.mp hR₀
  have hw_neg : ‖-w‖ < 1 := by simpa using hw
  let R := bassanelliAut w ∘ R₀ ∘ bassanelliAut (-w)
  rw [isHolomorphicRetract_iff]
  refine ⟨R, isHolomorphicRetraction_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (differentiableOn_bassanelliAut hw).comp
      (hR₀_diff.comp (differentiableOn_bassanelliAut hw_neg) (mapsTo_bassanelliAut hw_neg))
      (hR₀_maps.comp (mapsTo_bassanelliAut hw_neg))
  · exact (mapsTo_bassanelliAut hw).comp (hR₀_maps.comp (mapsTo_bassanelliAut hw_neg))
  · intro a ha; have ha' := mapsTo_bassanelliAut hw_neg ha
    simp only [R, Function.comp_apply, bassanelliAut_neg_apply hw (hR₀_maps ha'), hR₀_idem _ ha']
  · ext b; refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨R₀ (bassanelliAut (-w) a), himg ▸ ⟨_, mapsTo_bassanelliAut hw_neg ha, rfl⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      rcases (himg ▸ ha : a ∈ R₀ '' symmMatrixTwoBall) with ⟨c, hc, rfl⟩
      refine ⟨bassanelliAut w (R₀ c), mapsTo_bassanelliAut hw (hR₀_maps hc), ?_⟩
      simp only [R, Function.comp_apply, bassanelliAut_neg_apply hw (hR₀_maps hc), hR₀_idem _ hc]

/-- For $\|w\| < 1$, `bassanelliAut w '' symmMatrixDiagSlice` is a $2$-dimensional complex
submanifold. -/
theorem isComplexSubmanifold_image_bassanelliAut {w : ℂ} (hw : ‖w‖ < 1) :
    IsComplexSubmanifold 2 (bassanelliAut w '' symmMatrixDiagSlice) := by
  have hw_neg : ‖-w‖ < 1 := by simpa using hw
  have hM_conn : IsConnected symmMatrixDiagSlice :=
    ⟨⟨0, zero_mem_symmMatrixTwoBall, rfl⟩, Convex.isPreconnected fun a ha b hb s t hs ht h ↦
      ⟨convex_symmMatrixTwoBall ha.1 hb.1 hs ht h, by simp [ha.2, hb.2]⟩⟩
  have hS_conn : IsConnected (bassanelliAut w '' symmMatrixDiagSlice) :=
    hM_conn.image _ ((differentiableOn_bassanelliAut hw).continuousOn.mono fun _ h ↦ h.1)
  have hswap_inv (z : Fin 3 → ℂ) : swap12CLE (swap12CLE z) = z :=
    fin3_eq (by simp [swap12CLE]) (by simp [swap12CLE]) (by simp [swap12CLE])
  rw [isComplexSubmanifold_iff]
  refine ⟨hS_conn, 3, ContinuousLinearEquiv.refl ℂ (Fin 3 → ℂ), ?_⟩
  rw [show (ContinuousLinearEquiv.refl ℂ (Fin 3 → ℂ)) '' (bassanelliAut w '' symmMatrixDiagSlice) =
      bassanelliAut w '' symmMatrixDiagSlice by ext x; simp]
  refine ⟨hS_conn.nonempty, by decide, fun x ⟨a₀, ha₀, hx_eq⟩ ↦ ?_⟩
  subst hx_eq
  let e : OpenPartialHomeomorph (Fin 3 → ℂ) (Fin 3 → ℂ) :=
    { toFun := swap12CLE ∘ bassanelliAut (-w), invFun := bassanelliAut w ∘ swap12CLE
      source := symmMatrixTwoBall, target := swap12CLE '' symmMatrixTwoBall
      map_source' := fun z hz ↦ ⟨bassanelliAut (-w) z, mapsTo_bassanelliAut hw_neg hz, rfl⟩
      map_target' := by
        rintro _ ⟨z, hz, rfl⟩; simp only [Function.comp_apply, hswap_inv]
        exact mapsTo_bassanelliAut hw hz
      left_inv' := fun z hz ↦ by
        simp only [Function.comp_apply, hswap_inv]; simpa using bassanelliAut_neg_apply hw_neg hz
      right_inv' := by
        rintro _ ⟨z, hz, rfl⟩; simp only [Function.comp_apply, hswap_inv,
          bassanelliAut_neg_apply hw hz]
      open_source := isOpen_symmMatrixTwoBall
      open_target := swap12CLE.toHomeomorph.isOpenMap _ isOpen_symmMatrixTwoBall
      continuousOn_toFun := swap12CLE.continuous.comp_continuousOn
        (differentiableOn_bassanelliAut hw_neg).continuousOn
      continuousOn_invFun := (differentiableOn_bassanelliAut hw).continuousOn.comp
        swap12CLE.continuous.continuousOn (by rintro _ ⟨z, hz, rfl⟩; rwa [hswap_inv]) }
  have he_app (y : Fin 3 → ℂ) : e y = swap12CLE (bassanelliAut (-w) y) := rfl
  refine ⟨e, mapsTo_bassanelliAut hw ha₀.1, ⟨fun z hz ↦
    (swap12CLE.toContinuousLinearMap.analyticAt _).comp (analyticOnNhd_bassanelliAut hw_neg z hz),
    fun _ ⟨z, hz, e'⟩ ↦ e' ▸ (analyticOnNhd_bassanelliAut hw _ ((hswap_inv z).symm ▸ hz)).comp
      (swap12CLE.toContinuousLinearMap.analyticAt _), fun z hz ↦ ?_⟩⟩
  simp only [he_app, Set.mem_ofPred_eq]
  refine ⟨fun hvan ↦ ⟨bassanelliAut (-w) z,
    ⟨mapsTo_bassanelliAut hw_neg hz, by simpa [swap12CLE] using hvan 2 (by omega)⟩,
    by simpa using bassanelliAut_neg_apply hw_neg hz⟩, ?_⟩
  rintro ⟨a, ha, rfl⟩ i hi; have hi2 : i = 2 := by omega
  subst hi2; rw [bassanelliAut_neg_apply hw ha.1]; simpa [swap12CLE] using ha.2

/-- `symmMatrixDiagSlice` is a $2$-dimensional complex submanifold. -/
theorem isComplexSubmanifold_symmMatrixDiagSlice : IsComplexSubmanifold 2 symmMatrixDiagSlice := by
  have h0 (b : Fin 3 → ℂ) (hb : b ∈ symmMatrixTwoBall) : bassanelliAut 0 b = b := by
    rw [bassanelliAut_eq_rational (w := 0) (by norm_num) hb]
    exact fin3_eq (by simp) (by simp) (by simp)
  have hid : bassanelliAut 0 '' symmMatrixDiagSlice = symmMatrixDiagSlice :=
    Subset.antisymm (by rintro _ ⟨b, hb, rfl⟩; rwa [h0 b hb.1]) (fun a ha ↦ ⟨a, ha, h0 a ha.1⟩)
  rw [← hid]; exact isComplexSubmanifold_image_bassanelliAut (by norm_num)

/-- When $0 < \|w\| < 1$, `bassanelliAut w '' symmMatrixDiagSlice` is disjoint from
$\mathcal{J}(\Lambda)$. -/
theorem disjoint_image_bassanelliAut_criticalSet {w : ℂ} (hw : ‖w‖ < 1) (hw0 : w ≠ 0) :
    Disjoint (bassanelliAut w '' symmMatrixDiagSlice)
      (criticalSet symmMatrixTwoBall tetrablockMap) := by
  rw [criticalSet_tetrablockMap, disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ ⟨-, hvan⟩
  obtain ⟨ha0, ha1, ha2⟩ := mem_symmMatrixDiagSlice_iff_norm_lt_one.mp ha
  have hrat := congrFun (bassanelliAut_eq_rational hw ha.1) 1
  simp only [ha1, zero_sub, mul_zero, sub_zero, mul_one, Matrix.cons_val_one,
    Matrix.cons_val_zero] at hrat
  rw [hrat, div_eq_zero_iff] at hvan
  rcases hvan with hnum | hden
  · have heq : conj w * a 0 * a 2 = w := by linear_combination hnum
    have hn := congrArg norm heq; rw [norm_mul, norm_mul, Complex.norm_conj] at hn
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have ha0_pos : 0 < ‖a 0‖ := norm_pos_iff.mpr fun h ↦
      hw0 (by rw [h] at heq; simpa using heq.symm)
    nlinarith [mul_lt_mul_of_pos_left ha2 ha0_pos]
  · exact bassanelli_denom_ne_zero hw ha.1 (by rw [ha1]; simpa using hden)

end BassanelliAutomorphisms

/-! ### 3. Young's Diagonal-Induced Automorphisms of $\mathbb{E}$ and Linear Symmetries -/

section YoungAutomorphisms

/-- Symmetric matrix coordinates of `Complex.matrixTwoMobius (symmMatrixEmbed ![a, 0, b])`. -/
noncomputable def symmDiagMobius (a b : ℂ) (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  let d := 1 - conj a * z 0 - conj b * z 2 + conj a * conj b * (z 0 * z 2 - z 1 ^ 2)
  let s : ℂ := (Real.sqrt (1 - ‖a‖ ^ 2) * Real.sqrt (1 - ‖b‖ ^ 2) : ℝ)
  ![(a - z 0 - a * conj b * z 2 + conj b * (z 0 * z 2 - z 1 ^ 2)) / d, -s * z 1 / d,
    (b - z 2 - conj a * b * z 0 + conj a * (z 0 * z 2 - z 1 ^ 2)) / d]

/-- Definitional unfolding of `symmDiagMobius`. -/
lemma symmDiagMobius_def (a b : ℂ) (z : Fin 3 → ℂ) :
    symmDiagMobius a b z =
      let d := 1 - conj a * z 0 - conj b * z 2 + conj a * conj b * (z 0 * z 2 - z 1 ^ 2)
      let s : ℂ := (Real.sqrt (1 - ‖a‖ ^ 2) * Real.sqrt (1 - ‖b‖ ^ 2) : ℝ)
      ![(a - z 0 - a * conj b * z 2 + conj b * (z 0 * z 2 - z 1 ^ 2)) / d, -s * z 1 / d,
        (b - z 2 - conj a * b * z 0 + conj a * (z 0 * z 2 - z 1 ^ 2)) / d] := rfl

/-- Young's involutive rational automorphism $\Phi_{a, b}$ of `tetrablock`. -/
noncomputable def tetrablockDiagAut (a b : ℂ) (x : Fin 3 → ℂ) : Fin 3 → ℂ :=
  let d := 1 - conj a * x 0 - conj b * x 1 + conj a * conj b * x 2
  ![(a - x 0 - a * conj b * x 1 + conj b * x 2) / d,
    (b - x 1 - conj a * b * x 0 + conj a * x 2) / d, (a * b - b * x 0 - a * x 1 + x 2) / d]

/-- Definitional unfolding of `tetrablockDiagAut`. -/
lemma tetrablockDiagAut_def (a b : ℂ) (x : Fin 3 → ℂ) :
    tetrablockDiagAut a b x =
      let d := 1 - conj a * x 0 - conj b * x 1 + conj a * conj b * x 2
      ![(a - x 0 - a * conj b * x 1 + conj b * x 2) / d,
        (b - x 1 - conj a * b * x 0 + conj a * x 2) / d,
        (a * b - b * x 0 - a * x 1 + x 2) / d] := rfl

private lemma diag_mem_symmMatrixTwoBall {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ![a, 0, b] ∈ symmMatrixTwoBall := (mem_symmMatrixDiagSlice_iff_norm_lt_one.mpr ⟨ha, rfl, hb⟩).1

private lemma tetrablockDiagAut_denom_ne_zero {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    {x : Fin 3 → ℂ} (hx : x ∈ tetrablock) :
    1 - conj a * x 0 - conj b * x 1 + conj a * conj b * x 2 ≠ 0 := fun h0 ↦ by
  obtain ⟨hx1, hω⟩ := mem_tetrablock_iff_forall_closedUnitDisc.mp hx
  have hlt := hω (conj b) (by simpa using hb.le)
  have hden : 1 - conj b * x 1 ≠ 0 := fun hd ↦ by
    have h1 : ‖conj b * x 1‖ = 1 := by rw [← sub_eq_zero.mp hd, norm_one]
    rw [norm_mul, Complex.norm_conj] at h1; nlinarith [norm_nonneg b, norm_nonneg (x 1)]
  have hrel : 1 - conj b * x 1 = conj a * (x 0 - conj b * x 2) := by linear_combination h0
  have ha_ne : conj a ≠ 0 := fun ha0 ↦ hden (by rw [ha0, zero_mul] at hrel; exact hrel)
  have hnum_ne : x 0 - conj b * x 2 ≠ 0 := fun hn ↦ hden (by rw [hn, mul_zero] at hrel; exact hrel)
  have hquot : (x 0 - conj b * x 2) / (1 - conj b * x 1) = (conj a)⁻¹ := by
    rw [hrel, div_eq_iff (mul_ne_zero ha_ne hnum_ne), inv_mul_cancel_left₀ ha_ne]
  rw [hquot, norm_inv, Complex.norm_conj, inv_lt_one₀ (norm_pos_iff.mpr (by simpa using ha_ne))]
    at hlt
  exact lt_asymm ha hlt

/-- Potapov–Hua Möbius transformation at $\mathrm{diag}(a, b)$ preserves symmetric matrices. -/
theorem symmMatrixEmbed_symmDiagMobius {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    {z : Fin 3 → ℂ} (hz : z ∈ symmMatrixTwoBall) :
    symmMatrixEmbed (symmDiagMobius a b z) =
      Complex.matrixTwoMobius (symmMatrixEmbed ![a, 0, b]) (symmMatrixEmbed z) := by
  let D := Complex.toMatrixTwo (symmMatrixEmbed ![a, 0, b])
  let Z := Complex.toMatrixTwo (symmMatrixEmbed z)
  have hD : D = Matrix.of ![![a, 0], ![0, b]] := toMatrixTwo_symmMatrixEmbed ![a, 0, b]
  have hDH : Dᴴ = Matrix.of ![![conj a, 0], ![0, conj b]] := by
    rw [hD]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hpa : 0 < 1 - ‖a‖ ^ 2 := sub_pos.mpr (sq_lt_one_iff₀ (norm_nonneg a) |>.mpr ha)
  have hpb : 0 < 1 - ‖b‖ ^ 2 := sub_pos.mpr (sq_lt_one_iff₀ (norm_nonneg b) |>.mpr hb)
  let sa := Real.sqrt (1 - ‖a‖ ^ 2); let sb := Real.sqrt (1 - ‖b‖ ^ 2)
  have hsa_ne : (sa : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpa).ne'
  have hsb_ne : (sb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpb).ne'
  have hsa_sq : (sa : ℂ) ^ 2 = 1 - conj a * a := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hpa.le, Complex.ofReal_sub, Complex.ofReal_one,
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
  have hsb_sq : (sb : ℂ) ^ 2 = 1 - conj b * b := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hpb.le, Complex.ofReal_sub, Complex.ofReal_one,
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
  have hP1 : 1 - D * Dᴴ = Matrix.of ![![((1 - ‖a‖ ^ 2 : ℝ) : ℂ), 0],
      ![0, ((1 - ‖b‖ ^ 2 : ℝ) : ℂ)]] := by
    ext i j; rw [hDH, hD]; fin_cases i <;> fin_cases j <;>
      simp [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have hP2 : 1 - Dᴴ * D = Matrix.of ![![((1 - ‖a‖ ^ 2 : ℝ) : ℂ), 0],
      ![0, ((1 - ‖b‖ ^ 2 : ℝ) : ℂ)]] := by
    ext i j; rw [hDH, hD]; fin_cases i <;> fin_cases j <;>
      simp [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
  have hDL : Complex.posHermSqrt2 (1 - D * Dᴴ) = Matrix.of ![![(sa : ℂ), 0], ![0, (sb : ℂ)]] :=
    hP1 ▸ posHermSqrt2_diag_pos hpa hpb
  have hDR : Complex.posHermSqrt2 (1 - Dᴴ * D) = Matrix.of ![![(sa : ℂ), 0], ![0, (sb : ℂ)]] :=
    hP2 ▸ posHermSqrt2_diag_pos hpa hpb
  let M : Matrix (Fin 2) (Fin 2) ℂ := 1 - Dᴴ * Z
  let d : ℂ := 1 - conj a * z 0 - conj b * z 2 + conj a * conj b * (z 0 * z 2 - z 1 ^ 2)
  have hZ : Z = Matrix.of ![![z 0, z 1], ![z 1, z 2]] := toMatrixTwo_symmMatrixEmbed z
  have hM : M = Matrix.of ![![1 - conj a * z 0, -conj a * z 1],
      ![-conj b * z 1, 1 - conj b * z 2]] := by
    dsimp only [M]; rw [hDH, hZ]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hM_det : M.det = d := by rw [hM, Matrix.det_fin_two]; dsimp only [d]; simp; ring
  have hd_ne : M.det ≠ 0 := Complex.slitPlane_ne_zero
    (Complex.det_one_sub_conjTranspose_mul_mem_slitPlane
      (mem_symmMatrixTwoBall_iff.mp (diag_mem_symmMatrixTwoBall ha hb))
      (mem_symmMatrixTwoBall_iff.mp hz))
  have hMadj : M.adjugate = Matrix.of ![![1 - conj b * z 2, conj a * z 1],
      ![conj b * z 1, 1 - conj a * z 0]] := by
    rw [hM, Matrix.adjugate_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hMinv : M⁻¹ = d⁻¹ • M.adjugate := hM_det ▸ Matrix.inv_eq_right_inv
    (by rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hd_ne, one_smul])
  have hsdm : symmDiagMobius a b z =
      ![(a - z 0 - a * conj b * z 2 + conj b * (z 0 * z 2 - z 1 ^ 2)) / d,
        -((sa : ℂ) * (sb : ℂ)) * z 1 / d,
        (b - z 2 - conj a * b * z 0 + conj a * (z 0 * z 2 - z 1 ^ 2)) / d] := by
    rw [symmDiagMobius_def]; simp only [Complex.ofReal_mul]; rfl
  apply Complex.toMatrixTwo.injective
  rw [hsdm, Complex.matrixTwoMobius_def, Complex.toMatrixTwo_toMatrixTwo_symm,
    toMatrixTwo_symmMatrixEmbed,
    show Complex.toMatrixTwo (symmMatrixEmbed ![a, 0, b]) = D from rfl,
    show Complex.toMatrixTwo (symmMatrixEmbed z) = Z from rfl, hDL, hDR, diag_two_inv hsa_ne hsb_ne,
    show 1 - Dᴴ * Z = M from rfl, hMinv, hMadj, hD, hZ]
  ext i j; fin_cases i <;> fin_cases j
  · simp [div_eq_inv_mul]; field_simp [hsa_ne]; ring
  · simp [div_eq_inv_mul]; field_simp [hsa_ne]; rw [hsa_sq]; ring
  · simp [div_eq_inv_mul]; field_simp [hsb_ne]; rw [hsb_sq]; ring
  · simp [div_eq_inv_mul]; field_simp [hsb_ne]; ring

/-- Equivariance of `symmDiagMobius a b` under off-diagonal sign flip. -/
theorem symmDiagMobius_neg_mid (a b : ℂ) (z : Fin 3 → ℂ) :
    symmDiagMobius a b ![z 0, -z 1, z 2] =
      ![symmDiagMobius a b z 0, -(symmDiagMobius a b z 1), symmDiagMobius a b z 2] := by
  rw [symmDiagMobius_def, symmDiagMobius_def]; exact fin3_eq (by simp) (by simp; ring) (by simp)

/-- Intertwining identity $\Lambda(\mathrm{symmDiagMobius}\,a\,b\,z) = \Phi_{a, b}(\Lambda(z))$. -/
theorem tetrablockMap_symmDiagMobius {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    {z : Fin 3 → ℂ} (hz : z ∈ symmMatrixTwoBall) :
    tetrablockMap (symmDiagMobius a b z) = tetrablockDiagAut a b (tetrablockMap z) := by
  have hx : tetrablockMap z ∈ tetrablock := by rw [tetrablock_def]; exact ⟨z, hz, rfl⟩
  have hd_ne := tetrablockDiagAut_denom_ne_zero ha hb hx
  rw [tetrablockMap_def] at hd_ne ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at hd_ne
  have hpa : 0 ≤ 1 - ‖a‖ ^ 2 := (sub_pos.mpr (sq_lt_one_iff₀ (norm_nonneg a) |>.mpr ha)).le
  have hpb : 0 ≤ 1 - ‖b‖ ^ 2 := (sub_pos.mpr (sq_lt_one_iff₀ (norm_nonneg b) |>.mpr hb)).le
  have hsa : ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ) ^ 2 = 1 - a * conj a := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hpa, Complex.ofReal_sub, Complex.ofReal_one,
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have hsb : ((Real.sqrt (1 - ‖b‖ ^ 2) : ℝ) : ℂ) ^ 2 = 1 - b * conj b := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hpb, Complex.ofReal_sub, Complex.ofReal_one,
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  rw [symmDiagMobius_def, tetrablockDiagAut_def, tetrablockMap_def]
  refine fin3_eq (by simp) (by simp) ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Complex.ofReal_mul]
  let d := 1 - conj a * z 0 - conj b * z 2 + conj a * conj b * (z 0 * z 2 - z 1 ^ 2)
  have hd_ne' : d ≠ 0 := hd_ne
  have hnum : (a - z 0 - a * conj b * z 2 + conj b * (z 0 * z 2 - z 1 ^ 2)) *
        (b - z 2 - conj a * b * z 0 + conj a * (z 0 * z 2 - z 1 ^ 2)) -
      (-((Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) * (Real.sqrt (1 - ‖b‖ ^ 2) : ℂ)) * z 1) ^ 2 =
      d * (a * b - b * z 0 - a * z 2 + (z 0 * z 2 - z 1 ^ 2)) := by
    calc _ = (a - z 0 - a * conj b * z 2 + conj b * (z 0 * z 2 - z 1 ^ 2)) *
            (b - z 2 - conj a * b * z 0 + conj a * (z 0 * z 2 - z 1 ^ 2)) -
          ((Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) ^ 2 * (Real.sqrt (1 - ‖b‖ ^ 2) : ℂ) ^ 2) * z 1 ^ 2 := by
            ring
      _ = d * (a * b - b * z 0 - a * z 2 + (z 0 * z 2 - z 1 ^ 2)) := by
            rw [hsa, hsb]; dsimp only [d]; ring
  change (_ / d) * (_ / d) - (_ / d) ^ 2 = _ / d
  rw [div_mul_div_comm, div_pow, ← sq d, ← sub_div, hnum, sq d, mul_div_mul_left _ _ hd_ne']

/-- For $\|a\| < 1$ and $\|b\| < 1$, `tetrablockDiagAut a b` maps `tetrablock` into itself. -/
theorem mapsTo_tetrablockDiagAut {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    MapsTo (tetrablockDiagAut a b) tetrablock tetrablock := by
  rintro _ ⟨z, hz, rfl⟩
  rw [← tetrablockMap_symmDiagMobius ha hb hz, tetrablock_def]
  refine ⟨symmDiagMobius a b z, ?_, rfl⟩
  rw [mem_symmMatrixTwoBall_iff, symmMatrixEmbed_symmDiagMobius ha hb hz]
  exact Complex.mapsTo_matrixTwoMobius (mem_symmMatrixTwoBall_iff.mp
    (diag_mem_symmMatrixTwoBall ha hb)) (mem_symmMatrixTwoBall_iff.mp hz)

/-- Involution law $\Phi_{a, b}(\Phi_{a, b}(x)) = x$ on `tetrablock`. -/
@[simp] theorem tetrablockDiagAut_involutive {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    {x : Fin 3 → ℂ} (hx : x ∈ tetrablock) :
    tetrablockDiagAut a b (tetrablockDiagAut a b x) = x := by
  rw [tetrablock_def] at hx; rcases hx with ⟨z, hz, rfl⟩
  have hwz : symmDiagMobius a b z ∈ symmMatrixTwoBall := by
    rw [mem_symmMatrixTwoBall_iff, symmMatrixEmbed_symmDiagMobius ha hb hz]
    exact Complex.mapsTo_matrixTwoMobius (mem_symmMatrixTwoBall_iff.mp
      (diag_mem_symmMatrixTwoBall ha hb)) (mem_symmMatrixTwoBall_iff.mp hz)
  rw [← tetrablockMap_symmDiagMobius ha hb hz, ← tetrablockMap_symmDiagMobius ha hb hwz]
  congr 1; apply symmMatrixEmbed_injective
  rw [symmMatrixEmbed_symmDiagMobius ha hb hwz, symmMatrixEmbed_symmDiagMobius ha hb hz]
  exact Complex.matrixTwoMobius_matrixTwoMobius
    (mem_symmMatrixTwoBall_iff.mp (diag_mem_symmMatrixTwoBall ha hb))
    (mem_symmMatrixTwoBall_iff.mp hz)

/-- For $\|a\| < 1$ and $\|b\| < 1$, `tetrablockDiagAut a b` is complex-analytic on `tetrablock`. -/
theorem analyticOnNhd_tetrablockDiagAut {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    AnalyticOnNhd ℂ (tetrablockDiagAut a b) tetrablock := fun x hx ↦ by
  have hx0 := (coordCLM 0).analyticAt x; have hx1 := (coordCLM 1).analyticAt x
  have hx2 := (coordCLM 2).analyticAt x
  have hd : AnalyticAt ℂ
      (fun y : Fin 3 → ℂ ↦ 1 - conj a * y 0 - conj b * y 1 + conj a * conj b * y 2) x :=
    ((analyticAt_const.sub (analyticAt_const.mul hx0)).sub (analyticAt_const.mul hx1)).add
      (analyticAt_const.mul hx2)
  have hd_ne := tetrablockDiagAut_denom_ne_zero ha hb hx
  change AnalyticAt ℂ (fun y ↦ tetrablockDiagAut a b y) x
  simp only [tetrablockDiagAut_def]; rw [analyticAt_pi_iff]; intro i; fin_cases i
  · exact (((analyticAt_const.sub hx0).sub (analyticAt_const.mul hx1)).add
      (analyticAt_const.mul hx2)).div hd hd_ne
  · exact (((analyticAt_const.sub hx1).sub (analyticAt_const.mul hx0)).add
      (analyticAt_const.mul hx2)).div hd hd_ne
  · exact (((analyticAt_const.sub (analyticAt_const.mul hx0)).sub
      (analyticAt_const.mul hx1)).add hx2).div hd hd_ne

/-- For $\|a\| < 1$ and $\|b\| < 1$, `tetrablockDiagAut a b` is holomorphic on `tetrablock`. -/
theorem differentiableOn_tetrablockDiagAut {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    DifferentiableOn ℂ (tetrablockDiagAut a b) tetrablock :=
  fun x hx ↦ (analyticOnNhd_tetrablockDiagAut ha hb x hx).differentiableAt.differentiableWithinAt

/-- For $\|a\| < 1$ and $\|b\| < 1$, `tetrablockDiagAut a b` is a biholomorphic automorphism. -/
theorem isBiholomorphicOn_tetrablockDiagAut {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    Complex.IsBiholomorphicOn (tetrablockDiagAut a b) tetrablock tetrablock :=
  Complex.IsBiholomorphicOn.of_inv (differentiableOn_tetrablockDiagAut ha hb)
    (differentiableOn_tetrablockDiagAut ha hb) (mapsTo_tetrablockDiagAut ha hb)
    (mapsTo_tetrablockDiagAut ha hb) (fun _ hx ↦ tetrablockDiagAut_involutive ha hb hx)
    (fun _ hx ↦ tetrablockDiagAut_involutive ha hb hx)

/-- `tetrablockDiagAut a b` maps $(a, b, a b) \in \mathcal{R}$ to $(0, 0, 0)$. -/
@[simp] theorem tetrablockDiagAut_royalPt (a b : ℂ) :
    tetrablockDiagAut a b ![a, b, a * b] = 0 := by
  rw [tetrablockDiagAut_def]; refine fin3_eq ?_ ?_ ?_ <;>
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Pi.zero_apply]; convert zero_div _ using 2; ring

/-- `tetrablockDiagAut a b` maps $(0, 0, 0)$ to $(a, b, a b) \in \mathcal{R}$. -/
@[simp] theorem tetrablockDiagAut_zero (a b : ℂ) : tetrablockDiagAut a b 0 = ![a, b, a * b] := by
  rw [tetrablockDiagAut_def]; exact fin3_eq (by simp) (by simp) (by simp)

/-- `tetrablockDiagAut a b` maps `royalVariety` onto `royalVariety`. -/
theorem image_tetrablockDiagAut_royalVariety {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    tetrablockDiagAut a b '' royalVariety = royalVariety := by
  have hmaps : MapsTo (tetrablockDiagAut a b) royalVariety royalVariety := fun x hx ↦ by
    have hx_tet := royalVariety_subset_tetrablock hx
    obtain ⟨hx0, hx1, hx2⟩ := mem_royalVariety_iff.mp hx
    obtain ⟨hw0, hw1, -⟩ := norm_lt_one_of_mem_tetrablock (mapsTo_tetrablockDiagAut ha hb hx_tet)
    have hd_ne := tetrablockDiagAut_denom_ne_zero ha hb hx_tet
    rw [mem_royalVariety_iff]; refine ⟨hw0, hw1, ?_⟩; rw [tetrablockDiagAut_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, hx2]
    have hfac1 : 1 - conj a * x 0 - conj b * x 1 + conj a * conj b * (x 0 * x 1) =
        (1 - conj a * x 0) * (1 - conj b * x 1) := by ring
    have hfac2 : (a - x 0 - a * conj b * x 1 + conj b * (x 0 * x 1)) *
        (b - x 1 - conj a * b * x 0 + conj a * (x 0 * x 1)) =
        ((1 - conj a * x 0) * (1 - conj b * x 1)) * (a * b - b * x 0 - a * x 1 + x 0 * x 1) := by
      ring
    have hd_fac : (1 - conj a * x 0) * (1 - conj b * x 1) ≠ 0 := by rwa [← hfac1, ← hx2]
    rw [hfac1, div_mul_div_comm, hfac2, mul_div_mul_left _ _ hd_fac]
  exact Subset.antisymm (image_subset_iff.mpr hmaps) fun x hx ↦
    ⟨tetrablockDiagAut a b x, hmaps hx, tetrablockDiagAut_involutive ha hb
      (royalVariety_subset_tetrablock hx)⟩

/-- Continuous $\mathbb{C}$-linear coordinate swap $(z_0, z_1, z_2) \mapsto (z_1, z_0, z_2)$. -/
noncomputable def tetrablockSwapAut : (Fin 3 → ℂ) ≃L[ℂ] (Fin 3 → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ ![z 1, z 0, z 2], invFun := fun z ↦ ![z 1, z 0, z 2]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp }
@[simp, grind =] lemma tetrablockSwapAut_apply (z : Fin 3 → ℂ) :
    tetrablockSwapAut z = ![z 1, z 0, z 2] := rfl
/-- `tetrablockSwapAut` preserves membership in `tetrablock`. -/
lemma tetrablockSwapAut_mem_tetrablock_iff {z : Fin 3 → ℂ} :
    tetrablockSwapAut z ∈ tetrablock ↔ z ∈ tetrablock := swap_mem_tetrablock_iff

/-- Continuous $\mathbb{C}$-linear diagonal scaling
$(z_0, z_1, z_2) \mapsto (u_0 z_0, u_1 z_1, u_0 u_1 z_2)$ for $u_0, u_1 \ne 0$. -/
noncomputable def tetrablockScaleAut {u₀ u₁ : ℂ} (hu₀ : u₀ ≠ 0) (hu₁ : u₁ ≠ 0) :
    (Fin 3 → ℂ) ≃L[ℂ] (Fin 3 → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ ![u₀ * z 0, u₁ * z 1, u₀ * u₁ * z 2]
      invFun := fun z ↦ ![u₀⁻¹ * z 0, u₁⁻¹ * z 1, (u₀ * u₁)⁻¹ * z 2]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun x ↦ by
        ext i; fin_cases i <;>
          (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons]; field_simp [hu₀, hu₁]; rfl)
      right_inv := fun x ↦ by
        ext i; fin_cases i <;>
          (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons]; field_simp [hu₀, hu₁]; rfl) }
@[simp, grind =] lemma tetrablockScaleAut_apply {u₀ u₁ : ℂ} (hu₀ : u₀ ≠ 0) (hu₁ : u₁ ≠ 0)
    (z : Fin 3 → ℂ) : tetrablockScaleAut hu₀ hu₁ z = ![u₀ * z 0, u₁ * z 1, u₀ * u₁ * z 2] := rfl
/-- When $\|u_0\| = 1$ and $\|u_1\| = 1$, `tetrablockScaleAut` preserves `tetrablock`. -/
theorem tetrablockScaleAut_mem_tetrablock_iff {u₀ u₁ : ℂ} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1)
    {z : Fin 3 → ℂ} :
    tetrablockScaleAut (norm_pos_iff.mp (hu₀ ▸ zero_lt_one))
      (norm_pos_iff.mp (hu₁ ▸ zero_lt_one)) z ∈ tetrablock ↔ z ∈ tetrablock := by
  have haux {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {w : Fin 3 → ℂ} (hw : w ∈ tetrablock) :
      ![u * w 0, v * w 1, u * v * w 2] ∈ tetrablock := by
    rw [mem_tetrablock_iff_snd] at hw ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, map_mul]
    have hv_conj : conj v * v = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hv, one_pow, Complex.ofReal_one]
    have h1 : u * w 0 - conj v * conj (w 1) * (u * v * w 2) = u * (w 0 - conj (w 1) * w 2) := by
      linear_combination -u * conj (w 1) * w 2 * hv_conj
    have h2 : u * w 0 * (v * w 1) - u * v * w 2 = u * v * (w 0 * w 1 - w 2) := by ring
    simp only [h1, h2, norm_mul, hu, hv, one_mul]; exact hw
  have hu₀_ne : u₀ ≠ 0 := norm_pos_iff.mp (hu₀ ▸ zero_lt_one)
  have hu₁_ne : u₁ ≠ 0 := norm_pos_iff.mp (hu₁ ▸ zero_lt_one)
  refine ⟨fun h ↦ ?_, haux hu₀ hu₁⟩
  have hh := haux (u := u₀⁻¹) (v := u₁⁻¹) (by simp [hu₀]) (by simp [hu₁]) h
  have heq : (![u₀⁻¹ * (u₀ * z 0), u₁⁻¹ * (u₁ * z 1), u₀⁻¹ * u₁⁻¹ * (u₀ * u₁ * z 2)] :
      Fin 3 → ℂ) = z := fin3_eq (by simp [hu₀_ne]) (by simp [hu₁_ne])
    (by simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        field_simp [hu₀_ne, hu₁_ne])
  simpa [tetrablockScaleAut_apply, heq] using hh

end YoungAutomorphisms

end Papers.arxiv_2406_18396
