module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. C. García-Naranjo, R. Ortega, A. J.
   Ureña, "Invariant measures as obstructions to attractors in dynamical systems and their role
   in nonholonomic mechanics", arXiv:2404.14156, https://arxiv.org/abs/2404.14156, DOI:
   https://doi.org/10.1134/s156035472456003x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14156.LinearStability
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.Basic

/-!
# Nonlinear Sink-Segment Attraction When $a_2 \neq 0$

This module formalizes the nonlinear Lyapunov stability and sink-segment attraction argument in
Theorem 1 (`\label{th:main-example}`, lines 816–824) of García-Naranjo, Ortega, and Ureña
(`arXiv:2404.14156`): when $a_2 \neq 0$, a closed segment $K$ of the equilibrium line $V_1$ of
Lebesgue measure zero attracts a nonempty open neighborhood $W \subset \mathbb{R}^3$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2404_14156.exists_zero_volume_attractor_of_a₂_ne_zero`: when $a_2 \neq 0$, a
  closed segment $K \subset V_1$ of Lebesgue measure zero attracts a nonempty open set
  $W \subset \mathbb{R}^3$.
-/

public section

namespace Papers.arxiv_2404_14156

open Filter MeasureTheory Topology

/-! ### Adapted basis along $V_1 \oplus W_1$ -/

private lemma crossProduct_zero (a b : Fin 3 → ℝ) :
    crossProduct a b 0 = a 1 * b 2 - a 2 * b 1 := rfl
private lemma crossProduct_one (a b : Fin 3 → ℝ) :
    crossProduct a b 1 = a 2 * b 0 - a 0 * b 2 := rfl
private lemma crossProduct_two (a b : Fin 3 → ℝ) :
    crossProduct a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

private noncomputable def sinkSign1 (p : CarrierRotorBody) : ℝ :=
  if p.a₂ < 0 then 1 else -1

private lemma sinkSign1_ne_zero (p : CarrierRotorBody) : sinkSign1 p ≠ 0 := by
  unfold sinkSign1; split_ifs <;> norm_num

private lemma sinkSign1_sq (p : CarrierRotorBody) : sinkSign1 p ^ 2 = 1 := by
  unfold sinkSign1; split_ifs <;> norm_num

private lemma sinkSign1_mul_a₂_neg (p : CarrierRotorBody) (ha₂ : p.a₂ ≠ 0) :
    sinkSign1 p * p.a₂ < 0 := by
  unfold sinkSign1
  split_ifs with hneg
  · linarith
  · have hpos : 0 < p.a₂ := lt_of_le_of_ne (not_lt.mp hneg) ha₂.symm
    linarith

private noncomputable def sinkVec1 (p : CarrierRotorBody) : Fin 3 → ℝ :=
  sinkSign1 p • eqVec1 p

private lemma sinkVec1_ne_zero (p : CarrierRotorBody) : sinkVec1 p ≠ 0 :=
  smul_ne_zero (sinkSign1_ne_zero p) (eqVec1_ne_zero p)

private def tangentBasis1 (p : CarrierRotorBody) : Fin 3 → ℝ :=
  ![-(p.a₁ * p.a₂ * p.K₃), p.«λ₁» + p.a₁ ^ 2 * p.K₃, 0]

private def tangentBasis2 (p : CarrierRotorBody) : Fin 3 → ℝ :=
  ![-(p.«λ₃» * p.a₁ * p.K₃), 0, (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (p.«λ₃» - p.«λ₁»)]

private lemma tangentBasis1_mem (p : CarrierRotorBody) :
    tangentBasis1 p ∈ tangentEllipsoidPlane p (sinkVec1 p) := by
  rw [mem_tangentEllipsoidPlane_iff]
  simp [tangentBasis1, sinkVec1, eqVec1_def, CarrierRotorBody.matrixKa_def, dotProduct,
    Matrix.mulVec, Fin.sum_univ_three]
  ring

private lemma tangentBasis2_mem (p : CarrierRotorBody) :
    tangentBasis2 p ∈ tangentEllipsoidPlane p (sinkVec1 p) := by
  rw [mem_tangentEllipsoidPlane_iff]
  simp [tangentBasis2, sinkVec1, eqVec1_def, CarrierRotorBody.matrixKa_def, dotProduct,
    Matrix.mulVec, Fin.sum_univ_three]
  ring

private noncomputable def adaptedBasisMatrix (p : CarrierRotorBody) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ ![sinkVec1 p, tangentBasis1 p, tangentBasis2 p] j i

private lemma adaptedBasisMatrix_det_ne_zero (p : CarrierRotorBody) :
    (adaptedBasisMatrix p).det ≠ 0 := by
  have hdet : (adaptedBasisMatrix p).det =
      sinkSign1 p * (p.«λ₁» + p.a₁ ^ 2 * p.K₃) *
        ((p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (p.«λ₃» - p.«λ₁») ^ 2 +
          p.«λ₃» * p.a₁ ^ 2 * p.K₃ ^ 2) := by
    simp [adaptedBasisMatrix, sinkVec1, eqVec1_def, tangentBasis1, tangentBasis2,
      Matrix.det_fin_three]
    ring
  rw [hdet]
  have hs : sinkSign1 p ≠ 0 := sinkSign1_ne_zero p
  have h3_pos : 0 < p.«λ₃» := p.«λ₃_pos»
  have hK3_nonneg : 0 ≤ p.K₃ := p.hK₃.le
  have h31 : p.«λ₃» - p.«λ₁» ≠ 0 :=
    sub_ne_zero.mpr (p.«λ₃_lt_λ₂».trans p.«λ₂_lt_λ₁»).ne
  have h1 : 0 < p.«λ₁» + p.a₁ ^ 2 * p.K₃ := by
    have : 0 ≤ p.a₁ ^ 2 * p.K₃ := mul_nonneg (sq_nonneg _) hK3_nonneg
    linarith [p.«λ₁_pos»]
  have hq : 0 < (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (p.«λ₃» - p.«λ₁») ^ 2 +
      p.«λ₃» * p.a₁ ^ 2 * p.K₃ ^ 2 := by
    have ha : 0 < (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * (p.«λ₃» - p.«λ₁») ^ 2 :=
      mul_pos h1 (sq_pos_of_ne_zero h31)
    have hb : 0 ≤ p.«λ₃» * p.a₁ ^ 2 * p.K₃ ^ 2 := by positivity
    linarith
  exact mul_ne_zero (mul_ne_zero hs h1.ne') hq.ne'

private noncomputable def adaptedCoordEquiv (p : CarrierRotorBody) :
    (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun z := (adaptedBasisMatrix p).mulVec z
  invFun v := (adaptedBasisMatrix p)⁻¹.mulVec v
  map_add' := Matrix.mulVec_add _
  map_smul' := Matrix.mulVec_smul _
  left_inv z := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (adaptedBasisMatrix_det_ne_zero p)), Matrix.one_mulVec]
  right_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (adaptedBasisMatrix_det_ne_zero p)), Matrix.one_mulVec]

private lemma adaptedCoordEquiv_apply (p : CarrierRotorBody) (z : Fin 3 → ℝ) :
    adaptedCoordEquiv p z =
      z 0 • sinkVec1 p + z 1 • tangentBasis1 p + z 2 • tangentBasis2 p := by
  ext i
  simp [adaptedCoordEquiv, adaptedBasisMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

private lemma suslovEnergy_adapted (p : CarrierRotorBody) (z : Fin 3 → ℝ) :
    suslovEnergy p (adaptedCoordEquiv p z) =
      (z 0) ^ 2 * suslovEnergy p (sinkVec1 p) +
        suslovEnergy p (z 1 • tangentBasis1 p + z 2 • tangentBasis2 p) := by
  have hw_orth : dotProduct (p.matrixKa.mulVec (sinkVec1 p))
      (z 1 • tangentBasis1 p + z 2 • tangentBasis2 p) = 0 :=
    (mem_tangentEllipsoidPlane_iff p (sinkVec1 p) _).mp
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (tangentBasis1_mem p))
        (Submodule.smul_mem _ _ (tangentBasis2_mem p)))
  rw [adaptedCoordEquiv_apply, add_assoc]
  set u := sinkVec1 p
  set w := z 1 • tangentBasis1 p + z 2 • tangentBasis2 p
  have hsym : dotProduct (p.matrixKa.mulVec w) u = dotProduct (p.matrixKa.mulVec u) w := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    have h01 : p.matrixKa 0 1 = p.matrixKa 1 0 := by simp [CarrierRotorBody.matrixKa_def]
    have h02 : p.matrixKa 0 2 = p.matrixKa 2 0 := by simp [CarrierRotorBody.matrixKa_def]
    have h12 : p.matrixKa 1 2 = p.matrixKa 2 1 := by simp [CarrierRotorBody.matrixKa_def]
    linear_combination (w 1 * u 0 - w 0 * u 1) * h01 + (w 2 * u 0 - w 0 * u 2) * h02 +
      (w 2 * u 1 - w 1 * u 2) * h12
  simp only [suslovEnergy_def, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hw_orth, hsym]
  ring

private lemma suslovField_adapted_split (p : CarrierRotorBody) (c : ℝ) (w : Fin 3 → ℝ) :
    suslovField p (c • sinkVec1 p + w) =
      c • p.matrixKaInv.mulVec (linearizationOp p p.«λ₁» (sinkVec1 p) w) + suslovField p w := by
  have hBa_u : p.matrixBa.mulVec (sinkVec1 p) = p.«λ₁» • sinkVec1 p := by
    simp [sinkVec1, Matrix.mulVec_smul, matrixBa_mulVec_eqVec1, smul_smul, mul_comm]
  have hu0 : p.«λ₁» * sinkVec1 p 0 = p.«λ₁» * sinkVec1 p 0 := rfl
  have hu1 : p.«λ₂» * sinkVec1 p 1 = p.«λ₁» * sinkVec1 p 1 := by
    simpa [CarrierRotorBody.matrixBa_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
      congrFun hBa_u 1
  have hu2 : -p.a₁ * p.K₃ * sinkVec1 p 0 + -p.a₂ * p.K₃ * sinkVec1 p 1 +
      p.«λ₃» * sinkVec1 p 2 = p.«λ₁» * sinkVec1 p 2 := by
    simpa [CarrierRotorBody.matrixBa_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
      congrFun hBa_u 2
  have hcross : crossProduct (p.matrixBa.mulVec (c • sinkVec1 p + w)) (c • sinkVec1 p + w) =
      c • linearizationOp p p.«λ₁» (sinkVec1 p) w + crossProduct (p.matrixBa.mulVec w) w := by
    ext i
    fin_cases i
    · simp [linearizationOp_def, CarrierRotorBody.matrixBa_def, Matrix.mulVec, crossProduct_zero,
        dotProduct, Fin.sum_univ_three]
      linear_combination c * (w 2 * hu1 - w 1 * hu2) +
        c ^ 2 * (sinkVec1 p 2 * hu1 - sinkVec1 p 1 * hu2)
    · simp [linearizationOp_def, CarrierRotorBody.matrixBa_def, Matrix.mulVec, crossProduct_one,
        dotProduct, Fin.sum_univ_three]
      linear_combination c * (w 0 * hu2 - w 2 * hu0) +
        c ^ 2 * (sinkVec1 p 0 * hu2 - sinkVec1 p 2 * hu0)
    · simp [linearizationOp_def, CarrierRotorBody.matrixBa_def, Matrix.mulVec, crossProduct_two,
        dotProduct, Fin.sum_univ_three]
      linear_combination c * (w 1 * hu0 - w 0 * hu1) +
        c ^ 2 * (sinkVec1 p 1 * hu0 - sinkVec1 p 0 * hu1)
  rw [suslovField_def, suslovField_def, hcross, Matrix.mulVec_add, Matrix.mulVec_smul]

private noncomputable def tangentPlaneEquiv (p : CarrierRotorBody) :
    (Fin 2 → ℝ) ≃ₗ[ℝ] tangentEllipsoidPlane p (sinkVec1 p) :=
  LinearEquiv.ofBijective
    { toFun := fun y ↦ ⟨y 0 • tangentBasis1 p + y 1 • tangentBasis2 p,
        Submodule.add_mem _ (Submodule.smul_mem _ _ (tangentBasis1_mem p))
          (Submodule.smul_mem _ _ (tangentBasis2_mem p))⟩
      map_add' := fun x y ↦ Subtype.ext (by
        change (x 0 + y 0) • tangentBasis1 p + (x 1 + y 1) • tangentBasis2 p =
          (x 0 • tangentBasis1 p + x 1 • tangentBasis2 p) +
            (y 0 • tangentBasis1 p + y 1 • tangentBasis2 p)
        module)
      map_smul' := fun c y ↦ Subtype.ext (by
        change (c * y 0) • tangentBasis1 p + (c * y 1) • tangentBasis2 p =
          c • (y 0 • tangentBasis1 p + y 1 • tangentBasis2 p)
        module) }
    ⟨fun x y hxy ↦ by
      have hval : x 0 • tangentBasis1 p + x 1 • tangentBasis2 p =
          y 0 • tangentBasis1 p + y 1 • tangentBasis2 p := congrArg Subtype.val hxy
      have heq : adaptedCoordEquiv p ![0, x 0, x 1] = adaptedCoordEquiv p ![0, y 0, y 1] := by
        simp [adaptedCoordEquiv_apply, hval]
      have hinj := (adaptedCoordEquiv p).injective heq
      ext i; fin_cases i
      · exact congrFun hinj 1
      · exact congrFun hinj 2,
     fun w ↦ by
      let z := (adaptedCoordEquiv p).symm w.1
      have hz : w.1 = z 0 • sinkVec1 p + (z 1 • tangentBasis1 p + z 2 • tangentBasis2 p) := by
        have h := (adaptedCoordEquiv p).apply_symm_apply w.1
        rw [adaptedCoordEquiv_apply, add_assoc] at h
        exact h.symm
      have hcompl := tangent_plane_direct_sum p (sinkVec1_ne_zero p)
      have hw_diff : w.1 - (z 1 • tangentBasis1 p + z 2 • tangentBasis2 p) ∈
          tangentEllipsoidPlane p (sinkVec1 p) :=
        Submodule.sub_mem _ w.2 (Submodule.add_mem _
          (Submodule.smul_mem _ _ (tangentBasis1_mem p))
          (Submodule.smul_mem _ _ (tangentBasis2_mem p)))
      have hz0_mem : z 0 • sinkVec1 p ∈
          Submodule.span ℝ {sinkVec1 p} ⊓ tangentEllipsoidPlane p (sinkVec1 p) := by
        refine ⟨Submodule.mem_span_singleton.mpr ⟨z 0, rfl⟩, ?_⟩
        have hsub : z 0 • sinkVec1 p = w.1 - (z 1 • tangentBasis1 p + z 2 • tangentBasis2 p) := by
          rw [hz]; abel
        rwa [hsub]
      rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hz0_mem
      refine ⟨![z 1, z 2], Subtype.ext ?_⟩
      simp [hz, hz0_mem]⟩

/-! ### Hurwitz linearization and 2D Lyapunov quadratic -/

private noncomputable def linTransverseOp (p : CarrierRotorBody) :
    tangentEllipsoidPlane p (sinkVec1 p) →ₗ[ℝ] tangentEllipsoidPlane p (sinkVec1 p) where
  toFun w := ⟨p.matrixKaInv.mulVec (linearizationOp p p.«λ₁» (sinkVec1 p) w.1),
    matrixKaInv_linearizationOp_mem_tangent p p.«λ₁» (sinkVec1 p) w.1⟩
  map_add' x y := Subtype.ext (by simp [linearizationOp_def, Matrix.mulVec_add, map_add])
  map_smul' c x := Subtype.ext (by simp [linearizationOp_def, Matrix.mulVec_smul, map_smul])

private noncomputable def linTransverseMatrix (p : CarrierRotorBody) : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
    ((tangentPlaneEquiv p).symm.toLinearMap.comp
      ((linTransverseOp p).comp (tangentPlaneEquiv p).toLinearMap))

private lemma linTransverseMatrix_hurwitz (p : CarrierRotorBody) (ha₂ : p.a₂ ≠ 0) :
    Matrix.trace (linTransverseMatrix p) < 0 ∧ 0 < (linTransverseMatrix p).det := by
  have hu₁_Ba : p.matrixBa.mulVec (sinkVec1 p) = p.«λ₁» • sinkVec1 p := by
    simp [sinkVec1, Matrix.mulVec_smul, matrixBa_mulVec_eqVec1, smul_smul, mul_comm]
  obtain ⟨_, _, _, hAJ_pos⟩ := lemma_AJ p hu₁_Ba (sinkVec1_ne_zero p) (tangentPlaneEquiv p)
  have hβ_pos : 0 < charPolyBeta p p.«λ₁» (sinkVec1 p) := by
    simp only [sinkVec1, charPolyBeta_smul, sinkSign1_sq, one_mul]
    exact charPolyBeta_eqVec1_pos p
  have hα_pos : 0 < charPolyAlpha p p.«λ₁» (sinkVec1 p) := by
    simp only [sinkVec1, charPolyAlpha_smul, charPolyAlpha_eqVec1]
    have h12 : 0 < p.«λ₁» - p.«λ₂» := sub_pos.mpr p.«λ₂_lt_λ₁»
    have h13 : 0 < p.«λ₁» - p.«λ₃» := sub_pos.mpr (p.«λ₃_lt_λ₂».trans p.«λ₂_lt_λ₁»)
    have hfac : 0 < p.K₃ * p.«λ₃» *
        (p.a₁ ^ 2 * p.K₃ * (p.«λ₁» - p.«λ₂») + p.«λ₁» * (p.«λ₁» - p.«λ₃»)) := by
      have ha : 0 ≤ p.a₁ ^ 2 * p.K₃ * (p.«λ₁» - p.«λ₂») :=
        mul_nonneg (mul_nonneg (sq_nonneg _) p.hK₃.le) h12.le
      have hb : 0 < p.«λ₁» * (p.«λ₁» - p.«λ₃») := mul_pos p.«λ₁_pos» h13
      exact mul_pos (mul_pos p.hK₃ p.«λ₃_pos») (by linarith only [ha, hb])
    have hneg : sinkSign1 p * p.a₂ * (p.K₃ * p.«λ₃» *
        (p.a₁ ^ 2 * p.K₃ * (p.«λ₁» - p.«λ₂») + p.«λ₁» * (p.«λ₁» - p.«λ₃»))) < 0 :=
      mul_neg_of_neg_of_pos (sinkSign1_mul_a₂_neg p ha₂) hfac
    linarith only [hneg]
  obtain ⟨hΔ_pos, _, _, hτ_neg_pair⟩ := hAJ_pos hβ_pos
  exact ⟨(hτ_neg_pair hα_pos).1, hΔ_pos⟩

private noncomputable def lyapMatrix2D (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (2 * (-Matrix.trace M) * M.det)) •
    (M.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (M - Matrix.trace M • 1).transpose * (M - Matrix.trace M • 1))

private lemma lyapMatrix2D_eq (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hτ : Matrix.trace M < 0) (hΔ : 0 < M.det) :
    lyapMatrix2D M * M + M.transpose * lyapMatrix2D M = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hCH : M * M - Matrix.trace M • M + M.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply]; ring)
  have hden : 2 * -(M 0 0 + M 1 1) * (M 0 0 * M 1 1 - M 0 1 * M 1 0) ≠ 0 := by
    have h0 := mul_ne_zero (mul_ne_zero two_ne_zero (neg_pos.mpr hτ).ne') hΔ.ne'
    simpa [Matrix.trace, Matrix.det_fin_two] using h0
  ext i j; fin_cases i <;> fin_cases j
  · have h00 : M 0 0 * M 0 0 + M 0 1 * M 1 0 - (M 0 0 + M 1 1) * M 0 0 +
        (M 0 0 * M 1 1 - M 0 1 * M 1 0) = 0 := by
      simpa [Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply] using congrFun (congrFun hCH 0) 0
    have hinv : (-(M 0 0 * M 1 1 ^ 2) + M 0 0 * M 0 1 * M 1 0 - M 0 0 ^ 2 * M 1 1 +
        M 1 1 * M 0 1 * M 1 0) * (-(M 0 0 * M 1 1 ^ 2) + M 0 0 * M 0 1 * M 1 0 -
        M 0 0 ^ 2 * M 1 1 + M 1 1 * M 0 1 * M 1 0)⁻¹ = 1 :=
      mul_inv_cancel₀ (fun h ↦ hden (by linear_combination 2 * h))
    simp [lyapMatrix2D, Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply]
    field_simp [hden]
    linear_combination (2 * M 1 1 + 2 * M 0 0) * h00 - 2 * hinv
  · have h01 : M 0 0 * M 0 1 + M 0 1 * M 1 1 - (M 0 0 + M 1 1) * M 0 1 = 0 := by
      simpa [Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply] using congrFun (congrFun hCH 0) 1
    have h10 : M 1 0 * M 0 0 + M 1 1 * M 1 0 - (M 0 0 + M 1 1) * M 1 0 = 0 := by
      simpa [Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply] using congrFun (congrFun hCH 1) 0
    simp [lyapMatrix2D, Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply]
    field_simp [hden]
    linear_combination (M 1 1 + M 0 0) * (h01 + h10)
  · have h01 : M 0 0 * M 0 1 + M 0 1 * M 1 1 - (M 0 0 + M 1 1) * M 0 1 = 0 := by
      simpa [Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply] using congrFun (congrFun hCH 0) 1
    have h10 : M 1 0 * M 0 0 + M 1 1 * M 1 0 - (M 0 0 + M 1 1) * M 1 0 = 0 := by
      simpa [Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply] using congrFun (congrFun hCH 1) 0
    simp [lyapMatrix2D, Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply]
    field_simp [hden]
    linear_combination (M 1 1 + M 0 0) * (h01 + h10)
  · have h11 : M 1 0 * M 0 1 + M 1 1 * M 1 1 - (M 0 0 + M 1 1) * M 1 1 +
        (M 0 0 * M 1 1 - M 0 1 * M 1 0) = 0 := by
      simpa [Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply] using congrFun (congrFun hCH 1) 1
    have hinv : (M 0 1 * M 1 1 * M 1 0 + M 0 1 * M 0 0 * M 1 0 - M 1 1 * M 0 0 ^ 2 -
        M 1 1 ^ 2 * M 0 0) * (M 0 1 * M 1 1 * M 1 0 + M 0 1 * M 0 0 * M 1 0 -
        M 1 1 * M 0 0 ^ 2 - M 1 1 ^ 2 * M 0 0)⁻¹ = 1 :=
      mul_inv_cancel₀ (fun h ↦ hden (by linear_combination 2 * h))
    simp [lyapMatrix2D, Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply]
    field_simp [hden]
    linear_combination (2 * M 1 1 + 2 * M 0 0) * h11 - 2 * hinv

private noncomputable def lyapQuad2D (P : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → ℝ) : ℝ :=
  dotProduct (P.mulVec y) y

private lemma lyapQuad2D_eq (M : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → ℝ) :
    lyapQuad2D (lyapMatrix2D M) y =
      (1 / (2 * (-Matrix.trace M) * M.det)) *
        (M.det * (y 0 ^ 2 + y 1 ^ 2) +
          ((M 0 0 - Matrix.trace M) * y 0 + M 0 1 * y 1) ^ 2 +
          (M 1 0 * y 0 + (M 1 1 - Matrix.trace M) * y 1) ^ 2) := by
  simp [lyapQuad2D, lyapMatrix2D, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma lyapQuad2D_bounds (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hτ : Matrix.trace M < 0) (hΔ : 0 < M.det) :
    ∃ cV_hi : ℝ, 0 < cV_hi ∧
      (∀ y : Fin 2 → ℝ, (1 / (2 * (-Matrix.trace M))) * (y 0 ^ 2 + y 1 ^ 2) ≤
        lyapQuad2D (lyapMatrix2D M) y) ∧
      (∀ y : Fin 2 → ℝ, lyapQuad2D (lyapMatrix2D M) y ≤ cV_hi * (y 0 ^ 2 + y 1 ^ 2)) := by
  let τ := Matrix.trace M
  let Δ := M.det
  let cV_hi : ℝ := (1 / (2 * (-τ) * Δ)) *
    (Δ + 2 * ((M 0 0 - τ) ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + (M 1 1 - τ) ^ 2))
  have hden : 0 < 2 * (-τ) * Δ := mul_pos (mul_pos zero_lt_two (neg_pos.mpr hτ)) hΔ
  have hcV_hi_pos : 0 < cV_hi := by
    have hnonneg : 0 ≤ 2 * ((M 0 0 - τ) ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + (M 1 1 - τ) ^ 2) := by
      positivity
    dsimp [cV_hi]
    exact mul_pos (one_div_pos.mpr hden) (by linarith only [hΔ, hnonneg])
  refine ⟨cV_hi, hcV_hi_pos, fun y ↦ ?_, fun y ↦ ?_⟩
  · rw [lyapQuad2D_eq]
    have hsq : 0 ≤ ((M 0 0 - τ) * y 0 + M 0 1 * y 1) ^ 2 +
        (M 1 0 * y 0 + (M 1 1 - τ) * y 1) ^ 2 := by positivity
    have hmul : (1 / (2 * (-τ) * Δ)) * (Δ * (y 0 ^ 2 + y 1 ^ 2)) ≤
        (1 / (2 * (-τ) * Δ)) * (Δ * (y 0 ^ 2 + y 1 ^ 2) +
          ((M 0 0 - τ) * y 0 + M 0 1 * y 1) ^ 2 +
          (M 1 0 * y 0 + (M 1 1 - τ) * y 1) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hsq]) (one_div_nonneg.mpr hden.le)
    have hsimp : (1 / (2 * (-τ) * Δ)) * (Δ * (y 0 ^ 2 + y 1 ^ 2)) =
        (1 / (2 * (-τ))) * (y 0 ^ 2 + y 1 ^ 2) := by
      dsimp [τ, Δ]
      field_simp [hΔ.ne']
    linarith only [hmul, hsimp]
  · rw [lyapQuad2D_eq]
    have hcs1 : ((M 0 0 - τ) * y 0 + M 0 1 * y 1) ^ 2 ≤
        2 * ((M 0 0 - τ) ^ 2 + M 0 1 ^ 2) * (y 0 ^ 2 + y 1 ^ 2) := by
      nlinarith only [sq_nonneg ((M 0 0 - τ) * y 1 - M 0 1 * y 0),
        sq_nonneg ((M 0 0 - τ) * y 0), sq_nonneg (M 0 1 * y 1)]
    have hcs2 : (M 1 0 * y 0 + (M 1 1 - τ) * y 1) ^ 2 ≤
        2 * (M 1 0 ^ 2 + (M 1 1 - τ) ^ 2) * (y 0 ^ 2 + y 1 ^ 2) := by
      nlinarith only [sq_nonneg (M 1 0 * y 1 - (M 1 1 - τ) * y 0),
        sq_nonneg (M 1 0 * y 0), sq_nonneg ((M 1 1 - τ) * y 1)]
    have hinv_pos : 0 < 1 / (2 * (-τ) * Δ) := one_div_pos.mpr hden
    dsimp [cV_hi, τ, Δ]
    nlinarith only [hcs1, hcs2, hinv_pos, hΔ, sq_nonneg (y 0), sq_nonneg (y 1)]

/-! ### Adapted transverse ODE and quadratic remainder estimate -/

private noncomputable def transverseQuadRem (p : CarrierRotorBody) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let φ_inv := (adaptedCoordEquiv p).symm
  let w := y 0 • tangentBasis1 p + y 1 • tangentBasis2 p
  ![φ_inv (suslovField p w) 1, φ_inv (suslovField p w) 2]

private lemma adaptedField_transverse_eq (p : CarrierRotorBody) (z : Fin 3 → ℝ) :
    let φ_inv := (adaptedCoordEquiv p).symm
    let y : Fin 2 → ℝ := ![z 1, z 2]
    ![φ_inv (suslovField p (adaptedCoordEquiv p z)) 1,
      φ_inv (suslovField p (adaptedCoordEquiv p z)) 2] =
      z 0 • (linTransverseMatrix p).mulVec y + transverseQuadRem p y := by
  intro φ_inv y
  rw [adaptedCoordEquiv_apply, add_assoc, suslovField_adapted_split]
  set w := z 1 • tangentBasis1 p + z 2 • tangentBasis2 p
  have hw_eq : w = y 0 • tangentBasis1 p + y 1 • tangentBasis2 p := rfl
  have hlin : p.matrixKaInv.mulVec (linearizationOp p p.«λ₁» (sinkVec1 p) w) =
      ((linTransverseMatrix p).mulVec y) 0 • tangentBasis1 p +
        ((linTransverseMatrix p).mulVec y) 1 • tangentBasis2 p := by
    have hTw : linTransverseOp p (tangentPlaneEquiv p y) =
        tangentPlaneEquiv p ((linTransverseMatrix p).mulVec y) := by
      apply (tangentPlaneEquiv p).symm.injective
      have hM := LinearMap.toMatrix_mulVec_repr (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
        ((tangentPlaneEquiv p).symm.toLinearMap.comp
          ((linTransverseOp p).comp (tangentPlaneEquiv p).toLinearMap)) y
      simp [linTransverseMatrix]
    have hv := congrArg Subtype.val hTw
    exact hv
  have hcoord_lin : φ_inv (p.matrixKaInv.mulVec (linearizationOp p p.«λ₁» (sinkVec1 p)
      (y 0 • tangentBasis1 p + y 1 • tangentBasis2 p))) =
      ![0, ((linTransverseMatrix p).mulVec y) 0, ((linTransverseMatrix p).mulVec y) 1] := by
    apply (adaptedCoordEquiv p).injective
    rw [(adaptedCoordEquiv p).apply_symm_apply, adaptedCoordEquiv_apply, ← hw_eq]
    simp [hlin]
  clear_value w
  subst hw_eq
  ext k
  fin_cases k
  · simp [φ_inv, transverseQuadRem, hcoord_lin, -mul_eq_mul_right_iff]
  · simp [φ_inv, transverseQuadRem, hcoord_lin, -mul_eq_mul_right_iff]

private lemma transverseQuadRem_poly (p : CarrierRotorBody) (k : Fin 2) :
    ∃ a b c : ℝ, ∀ y : Fin 2 → ℝ,
      transverseQuadRem p y k = a * y 0 ^ 2 + b * y 0 * y 1 + c * y 1 ^ 2 := by
  let φ_inv := (adaptedCoordEquiv p).symm
  let w1 := tangentBasis1 p
  let w2 := tangentBasis2 p
  have hw_split : ∀ y : Fin 2 → ℝ,
      suslovField p (y 0 • w1 + y 1 • w2) =
        (y 0 ^ 2) • suslovField p w1 +
        (y 0 * y 1) • p.matrixKaInv.mulVec
          (crossProduct (p.matrixBa.mulVec w1) w2 + crossProduct (p.matrixBa.mulVec w2) w1) +
        (y 1 ^ 2) • suslovField p w2 := fun y ↦ by
    simp only [suslovField_def, Matrix.mulVec_add, Matrix.mulVec_smul, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply]
    module
  let hidx : Fin 3 := if k = 0 then 1 else 2
  refine ⟨φ_inv (suslovField p w1) hidx,
    φ_inv (p.matrixKaInv.mulVec
      (crossProduct (p.matrixBa.mulVec w1) w2 + crossProduct (p.matrixBa.mulVec w2) w1)) hidx,
    φ_inv (suslovField p w2) hidx, fun y ↦ ?_⟩
  have hk : transverseQuadRem p y k = φ_inv (suslovField p (y 0 • w1 + y 1 • w2)) hidx := by
    fin_cases k <;> simp [transverseQuadRem, φ_inv, hidx, w1, w2]
  rw [hk, hw_split]
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma quad_form_abs_le (a b c : ℝ) (y : Fin 2 → ℝ) :
    |a * y 0 ^ 2 + b * y 0 * y 1 + c * y 1 ^ 2| ≤
      (|a| + |b| + |c|) * (y 0 ^ 2 + y 1 ^ 2) := by
  have h0 : |a * y 0 ^ 2| ≤ |a| * (y 0 ^ 2 + y 1 ^ 2) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (y 0))]
    nlinarith only [abs_nonneg a, sq_nonneg (y 1)]
  have h1 : |b * y 0 * y 1| ≤ |b| * (y 0 ^ 2 + y 1 ^ 2) := by
    have habs : |b * y 0 * y 1| = |b| * (|y 0| * |y 1|) := by simp [abs_mul, mul_assoc]
    rw [habs]
    have h2ab : 2 * (|y 0| * |y 1|) ≤ y 0 ^ 2 + y 1 ^ 2 := by
      nlinarith only [sq_nonneg (|y 0| - |y 1|), sq_abs (y 0), sq_abs (y 1)]
    nlinarith only [abs_nonneg b, h2ab, sq_nonneg (y 0), sq_nonneg (y 1)]
  have h2 : |c * y 1 ^ 2| ≤ |c| * (y 0 ^ 2 + y 1 ^ 2) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (y 1))]
    nlinarith only [abs_nonneg c, sq_nonneg (y 0)]
  calc
    |a * y 0 ^ 2 + b * y 0 * y 1 + c * y 1 ^ 2|
      ≤ |a * y 0 ^ 2 + b * y 0 * y 1| + |c * y 1 ^ 2| := abs_add_le _ _
    _ ≤ |a * y 0 ^ 2| + |b * y 0 * y 1| + |c * y 1 ^ 2| := by
        linarith only [abs_add_le (a * y 0 ^ 2) (b * y 0 * y 1)]
    _ ≤ (|a| + |b| + |c|) * (y 0 ^ 2 + y 1 ^ 2) := by linarith only [h0, h1, h2]

private lemma transverseQuadRem_bound (p : CarrierRotorBody) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ C_q : ℝ, 0 ≤ C_q ∧
      ∀ y : Fin 2 → ℝ, |2 * dotProduct (P.mulVec (transverseQuadRem p y)) y| ≤
        C_q * (|y 0| + |y 1|) * (y 0 ^ 2 + y 1 ^ 2) := by
  obtain ⟨a0, b0, c0, hq0⟩ := transverseQuadRem_poly p 0
  obtain ⟨a1, b1, c1, hq1⟩ := transverseQuadRem_poly p 1
  let B0 := |a0| + |b0| + |c0|
  let B1 := |a1| + |b1| + |c1|
  refine ⟨2 * (|P 0 0| * B0 + |P 0 1| * B1 + |P 1 0| * B0 + |P 1 1| * B1), by positivity,
    fun y ↦ ?_⟩
  have hq0_le : |transverseQuadRem p y 0| ≤ B0 * (y 0 ^ 2 + y 1 ^ 2) :=
    (hq0 y) ▸ quad_form_abs_le a0 b0 c0 y
  have hq1_le : |transverseQuadRem p y 1| ≤ B1 * (y 0 ^ 2 + y 1 ^ 2) :=
    (hq1 y) ▸ quad_form_abs_le a1 b1 c1 y
  have hdot : 2 * dotProduct (P.mulVec (transverseQuadRem p y)) y =
      2 * ((P 0 0 * transverseQuadRem p y 0 + P 0 1 * transverseQuadRem p y 1) * y 0 +
        (P 1 0 * transverseQuadRem p y 0 + P 1 1 * transverseQuadRem p y 1) * y 1) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  rw [hdot, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hy0_le : |y 0| ≤ |y 0| + |y 1| := le_add_of_nonneg_right (abs_nonneg _)
  have hy1_le : |y 1| ≤ |y 0| + |y 1| := le_add_of_nonneg_left (abs_nonneg _)
  have hsq_nonneg : 0 ≤ y 0 ^ 2 + y 1 ^ 2 := by positivity
  calc
    2 * |(P 0 0 * transverseQuadRem p y 0 + P 0 1 * transverseQuadRem p y 1) * y 0 +
          (P 1 0 * transverseQuadRem p y 0 + P 1 1 * transverseQuadRem p y 1) * y 1|
      ≤ 2 * (|(P 0 0 * transverseQuadRem p y 0 + P 0 1 * transverseQuadRem p y 1) * y 0| +
          |(P 1 0 * transverseQuadRem p y 0 + P 1 1 * transverseQuadRem p y 1) * y 1|) := by
        gcongr; exact abs_add_le _ _
    _ ≤ 2 * ((|P 0 0| * |transverseQuadRem p y 0| + |P 0 1| * |transverseQuadRem p y 1|) * |y 0| +
          (|P 1 0| * |transverseQuadRem p y 0| + |P 1 1| * |transverseQuadRem p y 1|) * |y 1|) := by
        gcongr
        · rw [abs_mul]; gcongr; exact (abs_add_le _ _).trans (by simp [abs_mul])
        · rw [abs_mul]; gcongr; exact (abs_add_le _ _).trans (by simp [abs_mul])
    _ ≤ 2 * ((|P 0 0| * (B0 * (y 0 ^ 2 + y 1 ^ 2)) + |P 0 1| * (B1 * (y 0 ^ 2 + y 1 ^ 2))) *
            (|y 0| + |y 1|) +
          (|P 1 0| * (B0 * (y 0 ^ 2 + y 1 ^ 2)) + |P 1 1| * (B1 * (y 0 ^ 2 + y 1 ^ 2))) *
            (|y 0| + |y 1|)) := by gcongr
    _ = 2 * (|P 0 0| * B0 + |P 0 1| * B1 + |P 1 0| * B0 + |P 1 1| * B1) *
          (|y 0| + |y 1|) * (y 0 ^ 2 + y 1 ^ 2) := by ring

private lemma transverseEnergy_upper (p : CarrierRotorBody) :
    ∃ C_E_up : ℝ, 0 < C_E_up ∧
      ∀ u : Fin 2 → ℝ,
        suslovEnergy p (u 0 • tangentBasis1 p + u 1 • tangentBasis2 p) ≤
          C_E_up * (u 0 ^ 2 + u 1 ^ 2) := by
  let C_E_up : ℝ := 2 * (suslovEnergy p (tangentBasis1 p) + suslovEnergy p (tangentBasis2 p)) + 1
  have hCE_up_pos : 0 < C_E_up := by
    have := suslovEnergy_nonneg p (tangentBasis1 p)
    have := suslovEnergy_nonneg p (tangentBasis2 p)
    dsimp [C_E_up]; linarith
  refine ⟨C_E_up, hCE_up_pos, fun u ↦ ?_⟩
  set w1 := tangentBasis1 p
  set w2 := tangentBasis2 p
  have h11 : 0 ≤ suslovEnergy p w1 := suslovEnergy_nonneg p w1
  have h22 : 0 ≤ suslovEnergy p w2 := suslovEnergy_nonneg p w2
  have hsub0 : 0 ≤ suslovEnergy p (u 0 • w1 - u 1 • w2) := suslovEnergy_nonneg p _
  have hpar : suslovEnergy p (u 0 • w1 + u 1 • w2) +
      suslovEnergy p (u 0 • w1 - u 1 • w2) =
      2 * (u 0 ^ 2 * suslovEnergy p w1 + u 1 ^ 2 * suslovEnergy p w2) := by
    simp only [suslovEnergy_def, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  dsimp [C_E_up]
  nlinarith only [h11, h22, hsub0, hpar, sq_nonneg (u 0), sq_nonneg (u 1)]

/-! ### Main sink-segment attraction theorem -/

/-- When $a_2 \neq 0$, a closed segment $K$ of the equilibrium line $V_1$ is a nonempty compact
forward-invariant set of Lebesgue measure zero that attracts a nonempty open set
$W \subset \mathbb{R}^3$ (Theorem `\ref{th:main-example}`, lines 816–824). -/
theorem exists_zero_volume_attractor_of_a₂_ne_zero (p : CarrierRotorBody) (ha₂ : p.a₂ ≠ 0) :
    ∃ (K W : Set (Fin 3 → ℝ)),
      K.Nonempty ∧ IsCompact K ∧ MeasureTheory.volume K = 0 ∧
      IsOpen W ∧ W.Nonempty ∧
      (∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → suslovFlow p t x ∈ K) ∧
      (∀ x ∈ W, Filter.Tendsto (fun t ↦ Metric.infDist (suslovFlow p t x) K)
        Filter.atTop (nhds 0)) := by
  obtain ⟨hτ_neg, hΔ_pos⟩ := linTransverseMatrix_hurwitz p ha₂
  let M := linTransverseMatrix p
  let P := lyapMatrix2D M
  let V := lyapQuad2D P
  have hLyap_alg : P * M + M.transpose * P = -(1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    lyapMatrix2D_eq M hτ_neg hΔ_pos
  obtain ⟨cV_hi, hcV_hi_pos, hV_lower, hV_upper⟩ := lyapQuad2D_bounds M hτ_neg hΔ_pos
  obtain ⟨C_q, hCq_nonneg, hCq_bound⟩ := transverseQuadRem_bound p P
  obtain ⟨C_E_up, hCE_up_pos, hE_trans_up⟩ := transverseEnergy_upper p
  have hu₁_eq : suslovField p (sinkVec1 p) = 0 := by
    rw [suslovField_eq_zero_iff]
    exact Or.inl ⟨sinkSign1 p, rfl⟩
  have hEu₁_pos : 0 < suslovEnergy p (sinkVec1 p) := by
    simp only [sinkVec1, suslovEnergy_smul, sinkSign1_sq, one_mul]
    exact suslovEnergy_eqVec1_pos p
  let τ : ℝ := Matrix.trace M
  have h2τ_pos : 0 < 2 * (-τ) := by dsimp [τ]; linarith only [hτ_neg]
  let r₀ : ℝ := 1 / (8 * (C_q + 1))
  have hr₀_pos : 0 < r₀ := by positivity
  let ε₁ : ℝ := (1 / (2 * (-τ))) * (r₀ ^ 2 / 4)
  let ε₂ : ℝ := (1 / (2 * (-τ))) * ((1 / 16) * suslovEnergy p (sinkVec1 p) / C_E_up)
  let ε₀ : ℝ := min ε₁ ε₂
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
  let φ_inv := (adaptedCoordEquiv p).symm
  let K : Set (Fin 3 → ℝ) := (fun c : ℝ ↦ c • sinkVec1 p) '' Set.Icc (1 / 2 : ℝ) 2
  let W : Set (Fin 3 → ℝ) :=
    {Ω | φ_inv Ω 0 ∈ Set.Ioo (7 / 8 : ℝ) (9 / 8) ∧ V ![φ_inv Ω 1, φ_inv Ω 2] < ε₀}
  refine ⟨K, W, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨1 • sinkVec1 p, ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  · exact isCompact_Icc.image (continuous_id.smul continuous_const)
  · have hsub : K ⊆ (Submodule.span ℝ {sinkVec1 p} : Set (Fin 3 → ℝ)) := by
      rintro _ ⟨c, _, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
    have hne_top : Submodule.span ℝ {sinkVec1 p} ≠ ⊤ := by
      intro htop
      have hw1 : tangentBasis1 p ∈ Submodule.span ℝ {sinkVec1 p} := htop ▸ Submodule.mem_top
      have hdisj := (tangent_plane_direct_sum p (sinkVec1_ne_zero p)).disjoint
      have hmem : tangentBasis1 p ∈
          Submodule.span ℝ {sinkVec1 p} ⊓ tangentEllipsoidPlane p (sinkVec1 p) :=
        ⟨hw1, tangentBasis1_mem p⟩
      rw [hdisj.eq_bot, Submodule.mem_bot] at hmem
      have h1 := congrFun hmem 1
      simp only [tangentBasis1, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at h1
      have hnonneg : 0 ≤ p.a₁ ^ 2 * p.K₃ := mul_nonneg (sq_nonneg _) p.hK₃.le
      linarith only [h1, hnonneg, p.«λ₁_pos»]
    exact MeasureTheory.measure_mono_null hsub
      (Measure.addHaar_submodule MeasureTheory.volume _ hne_top)
  · have hcont0 : Continuous fun Ω : Fin 3 → ℝ ↦ φ_inv Ω 0 :=
      (continuous_apply 0).comp φ_inv.toContinuousLinearMap.continuous
    have hcontV : Continuous fun Ω : Fin 3 → ℝ ↦ V ![φ_inv Ω 1, φ_inv Ω 2] := by
      have hpair : Continuous fun Ω : Fin 3 → ℝ ↦ (![φ_inv Ω 1, φ_inv Ω 2] : Fin 2 → ℝ) := by
        rw [continuous_pi_iff]
        intro i; fin_cases i
        · exact (continuous_apply 1).comp φ_inv.toContinuousLinearMap.continuous
        · exact (continuous_apply 2).comp φ_inv.toContinuousLinearMap.continuous
      have hV_cont : Continuous V := by
        have heq : V = fun y ↦ P 0 0 * y 0 * y 0 + P 0 1 * y 1 * y 0 +
            P 1 0 * y 0 * y 1 + P 1 1 * y 1 * y 1 := by
          ext y; simp [V, lyapQuad2D, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
        rw [heq]; fun_prop
      exact hV_cont.comp hpair
    exact (isOpen_Ioo.preimage hcont0).inter (isOpen_lt hcontV continuous_const)
  · refine ⟨sinkVec1 p, ?_⟩
    have hphi : φ_inv (sinkVec1 p) = ![1, 0, 0] := by
      apply (adaptedCoordEquiv p).injective
      rw [(adaptedCoordEquiv p).apply_symm_apply, adaptedCoordEquiv_apply]
      simp
    simp [W, hphi, V, lyapQuad2D, dotProduct, Matrix.mulVec, hε₀_pos]
    norm_num
  · rintro _ ⟨c, hc, rfl⟩ t _
    have heq0 : suslovField p (c • sinkVec1 p) = 0 := by
      rw [suslovField_smul, hu₁_eq, smul_zero]
    have hconst : suslovFlow p t (c • sinkVec1 p) = c • sinkVec1 p := by
      have hγ : ∀ s : ℝ,
          HasDerivAt (fun _ : ℝ ↦ c • sinkVec1 p) (suslovField p (c • sinkVec1 p)) s := fun s ↦ by
        rw [heq0]; exact hasDerivAt_const s (c • sinkVec1 p)
      exact (congrFun (eq_suslovFlow p hγ) t).symm
    rw [hconst]
    exact ⟨c, hc, rfl⟩
  · intro Ω hΩ
    obtain ⟨hc0, hV0⟩ := hΩ
    let z : ℝ → Fin 3 → ℝ := fun t ↦ φ_inv (suslovFlow p t Ω)
    let y : ℝ → Fin 2 → ℝ := fun t ↦ ![z t 1, z t 2]
    have hz_apply : ∀ t : ℝ, adaptedCoordEquiv p (z t) = suslovFlow p t Ω := fun t ↦
      (adaptedCoordEquiv p).apply_symm_apply _
    have hz_cont : Continuous z :=
      φ_inv.toContinuousLinearMap.continuous.comp
        ((contDiff_suslovFlow p).continuous.comp (Continuous.prodMk continuous_const continuous_id))
    have hy_cont : Continuous y := by
      rw [continuous_pi_iff]; intro i; fin_cases i
      · exact (continuous_apply 1).comp hz_cont
      · exact (continuous_apply 2).comp hz_cont
    have hV_cont : Continuous V := by
      have heq : V = fun u ↦ P 0 0 * u 0 * u 0 + P 0 1 * u 1 * u 0 +
          P 1 0 * u 0 * u 1 + P 1 1 * u 1 * u 1 := by
        ext u; simp [V, lyapQuad2D, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      rw [heq]; fun_prop
    have hz_deriv : ∀ t : ℝ, HasDerivAt z (φ_inv (suslovField p (suslovFlow p t Ω))) t := fun t ↦
      φ_inv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_suslovFlow p Ω t)
    have hy_deriv : ∀ t : ℝ,
        HasDerivAt y (z t 0 • M.mulVec (y t) + transverseQuadRem p (y t)) t := fun t ↦ by
      have hd1 : HasDerivAt (fun s ↦ z s 1) (φ_inv (suslovField p (suslovFlow p t Ω)) 1) t :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt
          t (hz_deriv t)
      have hd2 : HasDerivAt (fun s ↦ z s 2) (φ_inv (suslovField p (suslovFlow p t Ω)) 2) t :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt.comp_hasDerivAt
          t (hz_deriv t)
      have hsum : HasDerivAt (fun s ↦ ∑ i : Fin 2, Pi.single i (y s i))
          (∑ i : Fin 2, Pi.single i (if i = 0 then φ_inv (suslovField p (suslovFlow p t Ω)) 1
            else φ_inv (suslovField p (suslovFlow p t Ω)) 2)) t :=
        HasDerivAt.fun_sum fun i _ ↦ by
          fin_cases i
          · exact (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)
              |>.hasFDerivAt.comp_hasDerivAt t hd1
          · exact (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
              |>.hasFDerivAt.comp_hasDerivAt t hd2
      have hfun : (fun s ↦ ∑ i : Fin 2, Pi.single i (y s i)) = y := by
        ext s i; fin_cases i <;> simp [y]
      have heq := adaptedField_transverse_eq p (z t)
      rw [hz_apply t] at heq
      dsimp only at heq
      have hval : (∑ i : Fin 2, Pi.single i
          (if i = 0 then φ_inv (suslovField p (suslovFlow p t Ω)) 1
          else φ_inv (suslovField p (suslovFlow p t Ω)) 2)) =
          z t 0 • M.mulVec (y t) + transverseQuadRem p (y t) := by
        ext i; fin_cases i
        · simpa [M, y, φ_inv] using congrFun heq 0
        · simpa [M, y, φ_inv] using congrFun heq 1
      rwa [hfun, hval] at hsum
    have hV_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ V (y s))
        (-z t 0 * ((y t 0) ^ 2 + (y t 1) ^ 2) +
          2 * dotProduct (P.mulVec (transverseQuadRem p (y t))) (y t)) t := fun t ↦ by
      have hd0 :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt
          t (hy_deriv t)
      have hd1 :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt
          t (hy_deriv t)
      have hV_poly : ∀ u : Fin 2 → ℝ,
          V u = P 0 0 * u 0 * u 0 + (P 0 1 + P 1 0) * u 0 * u 1 + P 1 1 * u 1 * u 1 := fun u ↦ by
        simp [V, lyapQuad2D, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      have hdV : HasDerivAt (fun s ↦ V (y s))
          (P 0 0 * ((z t 0 • M.mulVec (y t) + transverseQuadRem p (y t)) 0 * y t 0 +
            y t 0 * (z t 0 • M.mulVec (y t) + transverseQuadRem p (y t)) 0) +
           (P 0 1 + P 1 0) * ((z t 0 • M.mulVec (y t) + transverseQuadRem p (y t)) 0 * y t 1 +
            y t 0 * (z t 0 • M.mulVec (y t) + transverseQuadRem p (y t)) 1) +
           P 1 1 * ((z t 0 • M.mulVec (y t) + transverseQuadRem p (y t)) 1 * y t 1 +
            y t 1 * (z t 0 • M.mulVec (y t) + transverseQuadRem p (y t)) 1)) t := by
        have hfn : (fun s ↦ V (y s)) = fun s ↦
            P 0 0 * (y s 0 * y s 0) + (P 0 1 + P 1 0) * (y s 0 * y s 1) +
              P 1 1 * (y s 1 * y s 1) := by
          ext s; rw [hV_poly]; ring
        rw [hfn]
        exact (((hd0.mul hd0).const_mul (P 0 0)).add
          ((hd0.mul hd1).const_mul (P 0 1 + P 1 0))).add ((hd1.mul hd1).const_mul (P 1 1))
      refine hdV.congr_deriv ?_
      have hP_symm : P 0 1 = P 1 0 := by
        simp only [P, lyapMatrix2D, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
          not_false_eq_true, Fin.sum_univ_two, smul_eq_mul]
        ring
      have hPM00 := congrFun (congrFun hLyap_alg 0) 0
      have hPM01 := congrFun (congrFun hLyap_alg 0) 1
      have hPM10 := congrFun (congrFun hLyap_alg 1) 0
      have hPM11 := congrFun (congrFun hLyap_alg 1) 1
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Matrix.neg_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one,
        one_ne_zero, not_false_eq_true] at hPM00 hPM01 hPM10 hPM11
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
        Fin.sum_univ_two]
      linear_combination z t 0 * (y t 0 ^ 2 * hPM00 + y t 0 * y t 1 * (hPM01 + hPM10) +
        y t 1 ^ 2 * hPM11) +
        (y t 1 * transverseQuadRem p (y t) 0 - y t 0 * transverseQuadRem p (y t) 1) * hP_symm
    let κ : ℝ := (1 / 2) / cV_hi
    have hκ_pos : 0 < κ := by positivity
    have hstep : ∀ t : ℝ, V (y t) ≤ ε₀ → 0 ≤ z t 0 →
        z t 0 ∈ Set.Ioo (3 / 4 : ℝ) (3 / 2) ∧
        deriv (fun s ↦ V (y s)) t ≤ -κ * V (y t) := by
      intro t hVt hzt_nonneg
      have hy_sq : y t 0 ^ 2 + y t 1 ^ 2 ≤ 2 * (-τ) * V (y t) := by
        have h1 : (1 / (2 * (-τ))) * (y t 0 ^ 2 + y t 1 ^ 2) ≤ V (y t) := hV_lower (y t)
        have hmul := mul_le_mul_of_nonneg_left h1 h2τ_pos.le
        have hcancel : (2 * (-τ)) * ((1 / (2 * (-τ))) * (y t 0 ^ 2 + y t 1 ^ 2)) =
            y t 0 ^ 2 + y t 1 ^ 2 := by
          rw [← mul_assoc, mul_one_div_cancel h2τ_pos.ne', one_mul]
        linarith only [hmul, hcancel]
      have hy_r0 : y t 0 ^ 2 + y t 1 ^ 2 ≤ r₀ ^ 2 / 4 := by
        have h1 : V (y t) ≤ ε₁ := hVt.trans (min_le_left _ _)
        dsimp [ε₁] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 h2τ_pos.le
        have hcancel : (2 * (-τ)) * ((1 / (2 * (-τ))) * (r₀ ^ 2 / 4)) = r₀ ^ 2 / 4 := by
          rw [← mul_assoc, mul_one_div_cancel h2τ_pos.ne', one_mul]
        linarith only [hy_sq, hmul, hcancel]
      have hEw_t : suslovEnergy p (y t 0 • tangentBasis1 p + y t 1 • tangentBasis2 p) <
          (1 / 8) * suslovEnergy p (sinkVec1 p) := by
        have h1 : V (y t) ≤ ε₂ := hVt.trans (min_le_right _ _)
        dsimp [ε₂] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 h2τ_pos.le
        have hcancel : (2 * (-τ)) *
            ((1 / (2 * (-τ))) * ((1 / 16) * suslovEnergy p (sinkVec1 p) / C_E_up)) =
            (1 / 16) * suslovEnergy p (sinkVec1 p) / C_E_up := by
          rw [← mul_assoc, mul_one_div_cancel h2τ_pos.ne', one_mul]
        have h2 : y t 0 ^ 2 + y t 1 ^ 2 ≤ (1 / 16) * suslovEnergy p (sinkVec1 p) / C_E_up := by
          linarith only [hy_sq, hmul, hcancel]
        have h3 := hE_trans_up (y t)
        have h4 : C_E_up * (y t 0 ^ 2 + y t 1 ^ 2) ≤ (1 / 16) * suslovEnergy p (sinkVec1 p) :=
          (mul_le_mul_of_nonneg_left h2 hCE_up_pos.le).trans_eq (mul_div_cancel₀ _ hCE_up_pos.ne')
        linarith only [h3, h4, hEu₁_pos]
      have hEw0 : suslovEnergy p (y 0 0 • tangentBasis1 p + y 0 1 • tangentBasis2 p) <
          (1 / 8) * suslovEnergy p (sinkVec1 p) := by
        have hV0_le : V (y 0) ≤ ε₀ := by simpa [y, z, suslovFlow_zero] using hV0.le
        have h1 : V (y 0) ≤ ε₂ := hV0_le.trans (min_le_right _ _)
        dsimp [ε₂] at h1
        have hy0_sq : y 0 0 ^ 2 + y 0 1 ^ 2 ≤ 2 * (-τ) * V (y 0) := by
          have hl : (1 / (2 * (-τ))) * (y 0 0 ^ 2 + y 0 1 ^ 2) ≤ V (y 0) := hV_lower (y 0)
          have hm := mul_le_mul_of_nonneg_left hl h2τ_pos.le
          have hc : (2 * (-τ)) * ((1 / (2 * (-τ))) * (y 0 0 ^ 2 + y 0 1 ^ 2)) =
              y 0 0 ^ 2 + y 0 1 ^ 2 := by
            rw [← mul_assoc, mul_one_div_cancel h2τ_pos.ne', one_mul]
          linarith only [hm, hc]
        have hmul := mul_le_mul_of_nonneg_left h1 h2τ_pos.le
        have hcancel : (2 * (-τ)) *
            ((1 / (2 * (-τ))) * ((1 / 16) * suslovEnergy p (sinkVec1 p) / C_E_up)) =
            (1 / 16) * suslovEnergy p (sinkVec1 p) / C_E_up := by
          rw [← mul_assoc, mul_one_div_cancel h2τ_pos.ne', one_mul]
        have h2 : y 0 0 ^ 2 + y 0 1 ^ 2 ≤ (1 / 16) * suslovEnergy p (sinkVec1 p) / C_E_up := by
          linarith only [hy0_sq, hmul, hcancel]
        have h3 := hE_trans_up (y 0)
        have h4 : C_E_up * (y 0 0 ^ 2 + y 0 1 ^ 2) ≤ (1 / 16) * suslovEnergy p (sinkVec1 p) :=
          (mul_le_mul_of_nonneg_left h2 hCE_up_pos.le).trans_eq (mul_div_cancel₀ _ hCE_up_pos.ne')
        linarith only [h3, h4, hEu₁_pos]
      have hE_eq : suslovEnergy p (suslovFlow p t Ω) =
          (z t 0) ^ 2 * suslovEnergy p (sinkVec1 p) +
            suslovEnergy p (y t 0 • tangentBasis1 p + y t 1 • tangentBasis2 p) := by
        have h := congrArg (suslovEnergy p) (hz_apply t)
        rw [suslovEnergy_adapted] at h
        simpa [y] using h.symm
      have hE0_eq : suslovEnergy p Ω =
          (z 0 0) ^ 2 * suslovEnergy p (sinkVec1 p) +
            suslovEnergy p (y 0 0 • tangentBasis1 p + y 0 1 • tangentBasis2 p) := by
        have h := suslovEnergy_adapted p (φ_inv Ω)
        rw [(adaptedCoordEquiv p).apply_symm_apply] at h
        simpa [z, y, suslovFlow_zero] using h
      rw [suslovEnergy_suslovFlow, hE0_eq] at hE_eq
      have hz0_in : z 0 0 ∈ Set.Ioo (7 / 8 : ℝ) (9 / 8) := by
        simpa [z, suslovFlow_zero] using hc0
      have hz0_sq_lo : (7 / 8 : ℝ) ^ 2 < (z 0 0) ^ 2 := by nlinarith only [hz0_in.1]
      have hz0_sq_hi : (z 0 0) ^ 2 < (9 / 8 : ℝ) ^ 2 := by nlinarith only [hz0_in.1, hz0_in.2]
      have hEw_t_nonneg : 0 ≤ suslovEnergy p (y t 0 • tangentBasis1 p + y t 1 • tangentBasis2 p) :=
        suslovEnergy_nonneg p _
      have hEw0_nonneg : 0 ≤ suslovEnergy p (y 0 0 • tangentBasis1 p + y 0 1 • tangentBasis2 p) :=
        suslovEnergy_nonneg p _
      have hzt_sq_lo : (3 / 4 : ℝ) ^ 2 < (z t 0) ^ 2 := by
        nlinarith only [hE_eq, hEu₁_pos, hz0_sq_lo, hEw_t, hEw0_nonneg]
      have hzt_sq_hi : (z t 0) ^ 2 < (3 / 2 : ℝ) ^ 2 := by
        nlinarith only [hE_eq, hEu₁_pos, hz0_sq_hi, hEw0, hEw_t_nonneg]
      have hzt_lo : 3 / 4 < z t 0 := by nlinarith only [hzt_sq_lo, hzt_nonneg]
      have hzt_hi : z t 0 < 3 / 2 := by nlinarith only [hzt_sq_hi, hzt_nonneg]
      refine ⟨⟨hzt_lo, hzt_hi⟩, ?_⟩
      have hy0_abs : |y t 0| ≤ r₀ / 2 := by
        have hsq : |y t 0| ^ 2 ≤ (r₀ / 2) ^ 2 := by
          rw [sq_abs]; nlinarith only [hy_r0, sq_nonneg (y t 1)]
        nlinarith only [hsq, abs_nonneg (y t 0), hr₀_pos]
      have hy1_abs : |y t 1| ≤ r₀ / 2 := by
        have hsq : |y t 1| ^ 2 ≤ (r₀ / 2) ^ 2 := by
          rw [sq_abs]; nlinarith only [hy_r0, sq_nonneg (y t 0)]
        nlinarith only [hsq, abs_nonneg (y t 1), hr₀_pos]
      have hCq_r0 : C_q * (|y t 0| + |y t 1|) ≤ 1 / 4 := by
        have hsum_le : |y t 0| + |y t 1| ≤ r₀ := by linarith only [hy0_abs, hy1_abs]
        have h1 : C_q * (|y t 0| + |y t 1|) ≤ (C_q + 1) * r₀ := by
          nlinarith only [hsum_le, hCq_nonneg, abs_nonneg (y t 0), abs_nonneg (y t 1)]
        have h2 : (C_q + 1) * r₀ = 1 / 8 := by
          dsimp [r₀]; field_simp [(by positivity : C_q + 1 ≠ 0)]
        linarith only [h1, h2]
      have hcub_le : 2 * dotProduct (P.mulVec (transverseQuadRem p (y t))) (y t) ≤
          (1 / 4) * (y t 0 ^ 2 + y t 1 ^ 2) := by
        have hb := (le_abs_self _).trans (hCq_bound (y t))
        nlinarith only [hb, hCq_r0, sq_nonneg (y t 0), sq_nonneg (y t 1)]
      have hderiv_eq : deriv (fun s ↦ V (y s)) t =
          -z t 0 * ((y t 0) ^ 2 + (y t 1) ^ 2) +
            2 * dotProduct (P.mulVec (transverseQuadRem p (y t))) (y t) :=
        (hV_deriv t).deriv
      have hV_mul : κ * V (y t) ≤ (1 / 2) * (y t 0 ^ 2 + y t 1 ^ 2) := by
        have hu := hV_upper (y t)
        have h1 : κ * V (y t) ≤ κ * (cV_hi * (y t 0 ^ 2 + y t 1 ^ 2)) :=
          mul_le_mul_of_nonneg_left hu hκ_pos.le
        have h2 : κ * (cV_hi * (y t 0 ^ 2 + y t 1 ^ 2)) = (1 / 2) * (y t 0 ^ 2 + y t 1 ^ 2) := by
          dsimp [κ]; field_simp [hcV_hi_pos.ne']
        linarith only [h1, h2]
      rw [hderiv_eq]
      nlinarith only [hzt_lo, hcub_le, hV_mul, sq_nonneg (y t 0), sq_nonneg (y t 1)]
    have htrap : ∀ t : ℝ, 0 ≤ t → V (y t) < ε₀ ∧ 0 < z t 0 := by
      by_contra hnot
      push Not at hnot
      let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ ¬ (V (y t) < ε₀ ∧ 0 < z t 0)}
      have hS_ne : S.Nonempty := by
        obtain ⟨t₀, ht₀_nonneg, ht₀_bad⟩ := hnot
        refine ⟨t₀, ht₀_nonneg, fun hgood ↦ ?_⟩
        linarith only [ht₀_bad hgood.1, hgood.2]
      have hS_closed : IsClosed S := by
        have heq : S = {t : ℝ | 0 ≤ t} ∩ ({t : ℝ | ε₀ ≤ V (y t)} ∪ {t : ℝ | z t 0 ≤ 0}) := by
          ext t
          by_cases hV : V (y t) < ε₀
          · simp [S, hV]
          · have hge : ε₀ ≤ V (y t) := not_lt.mp hV
            simp [S, hV, hge]
        rw [heq]
        exact isClosed_Ici.inter
          ((isClosed_le continuous_const (hV_cont.comp hy_cont)).union
            (isClosed_le ((continuous_apply 0).comp hz_cont) continuous_const))
      let T : ℝ := sInf S
      have hT_mem : T ∈ S := hS_closed.csInf_mem hS_ne ⟨0, fun _ ht ↦ ht.1⟩
      have h0_good : V (y 0) < ε₀ ∧ 0 < z 0 0 := by
        have h0z : z 0 0 ∈ Set.Ioo (7 / 8 : ℝ) (9 / 8) := by simpa [z, suslovFlow_zero] using hc0
        exact ⟨by simpa [y, z, suslovFlow_zero] using hV0, by linarith only [h0z.1]⟩
      have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1 (fun h0 ↦ hT_mem.2 (h0 ▸ h0_good))
      have hIco : ∀ s ∈ Set.Ico (0 : ℝ) T, V (y s) < ε₀ ∧ 0 < z s 0 := by
        rintro s ⟨hs0, hsT⟩
        by_contra hbad
        exact not_le_of_gt hsT (csInf_le ⟨0, fun _ ht ↦ ht.1⟩ ⟨hs0, hbad⟩)
      have hT_le : V (y T) ≤ ε₀ ∧ 0 ≤ z T 0 := by
        have hlim_V : Tendsto (fun s ↦ V (y s)) (𝓝[<] T) (𝓝 (V (y T))) :=
          (hV_cont.comp hy_cont).continuousAt.continuousWithinAt
        have hlim_z : Tendsto (fun s ↦ z s 0) (𝓝[<] T) (𝓝 (z T 0)) :=
          ((continuous_apply 0).comp hz_cont).continuousAt.continuousWithinAt
        have hev : ∀ᶠ s in 𝓝[<] T, V (y s) ≤ ε₀ ∧ 0 ≤ z s 0 := by
          filter_upwards [Ico_mem_nhdsLT hT_pos] with s hs
          exact ⟨(hIco s hs).1.le, (hIco s hs).2.le⟩
        exact ⟨le_of_tendsto hlim_V (hev.mono fun _ h ↦ h.1),
          ge_of_tendsto hlim_z (hev.mono fun _ h ↦ h.2)⟩
      have hIcc_le : ∀ s ∈ Set.Icc (0 : ℝ) T, V (y s) ≤ ε₀ ∧ 0 ≤ z s 0 := by
        rintro s ⟨hs0, hsT⟩
        rcases eq_or_lt_of_le hsT with rfl | hlt
        · exact hT_le
        · exact ⟨(hIco s ⟨hs0, hlt⟩).1.le, (hIco s ⟨hs0, hlt⟩).2.le⟩
      have hantitone : AntitoneOn (fun s ↦ V (y s)) (Set.Icc 0 T) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
          (hV_cont.comp hy_cont).continuousOn
          (fun s _ ↦ (hV_deriv s).differentiableAt.differentiableWithinAt)
          fun s hs ↦ ?_
        obtain ⟨hs_le, hs_z⟩ := hIcc_le s (interior_subset hs)
        have hV_nonneg : 0 ≤ V (y s) := by
          have hl := hV_lower (y s)
          have hp : 0 ≤ (1 / (2 * (-τ))) * (y s 0 ^ 2 + y s 1 ^ 2) := by positivity
          linarith only [hl, hp]
        have hd := (hstep s hs_le hs_z).2
        nlinarith only [hd, hκ_pos, hV_nonneg]
      have hVT_lt : V (y T) < ε₀ :=
        lt_of_le_of_lt (hantitone ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩ hT_pos.le) h0_good.1
      have hzT_pos : 0 < z T 0 := by linarith only [(hstep T hT_le.1 hT_le.2).1.1]
      exact hT_mem.2 ⟨hVT_lt, hzT_pos⟩
    have hV_decay : ∀ t : ℝ, 0 ≤ t → V (y t) ≤ V (y 0) * Real.exp (-κ * t) := by
      intro t ht
      let g : ℝ → ℝ := fun s ↦ Real.exp (κ * s) * V (y s)
      have hg_deriv : ∀ s : ℝ, HasDerivAt g
          (Real.exp (κ * s) * (deriv (fun r ↦ V (y r)) s + κ * V (y s))) s := fun s ↦ by
        have he := ((hasDerivAt_id s).const_mul κ).exp
        have hd := he.mul (hV_deriv s)
        refine hd.congr_deriv ?_
        rw [(hV_deriv s).deriv]
        simp only [id_eq]
        ring
      have hg_anti : AntitoneOn g (Set.Ici 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hg_deriv s).differentiableAt.differentiableWithinAt)
          fun s hs ↦ ?_
        rw [(hg_deriv s).deriv]
        have hs_nonneg : 0 ≤ s := (interior_Ici (a := (0 : ℝ)) ▸ hs).le
        obtain ⟨hVs, hzs⟩ := htrap s hs_nonneg
        have hd := (hstep s hVs.le hzs.le).2
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith only [hd])
      have hle := hg_anti Set.self_mem_Ici ht ht
      simp only [g, mul_zero, Real.exp_zero, one_mul] at hle
      calc
        V (y t) = Real.exp (-κ * t) * (Real.exp (κ * t) * V (y t)) := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
        _ ≤ Real.exp (-κ * t) * V (y 0) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
        _ = V (y 0) * Real.exp (-κ * t) := mul_comm _ _
    have hV_tend : Tendsto (fun t ↦ V (y t)) atTop (nhds 0) := by
      have hlim : Tendsto (fun t ↦ V (y 0) * Real.exp (-κ * t)) atTop (nhds 0) := by
        have h1 : Tendsto (fun t : ℝ ↦ -κ * t) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ_pos) tendsto_id
        simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp h1)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
        have hl := hV_lower (y t)
        have hp : 0 ≤ (1 / (2 * (-τ))) * (y t 0 ^ 2 + y t 1 ^ 2) := by positivity
        linarith only [hl, hp]
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact hV_decay t ht
    have hy_sq_tend : Tendsto (fun t ↦ y t 0 ^ 2 + y t 1 ^ 2) atTop (nhds 0) := by
      have hlim : Tendsto (fun t ↦ 2 * (-τ) * V (y t)) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := 2 * (-τ))).mul hV_tend
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
      · filter_upwards with t; positivity
      · filter_upwards with t
        have h1 : (1 / (2 * (-τ))) * (y t 0 ^ 2 + y t 1 ^ 2) ≤ V (y t) := hV_lower (y t)
        have hm := mul_le_mul_of_nonneg_left h1 h2τ_pos.le
        have hc : (2 * (-τ)) * ((1 / (2 * (-τ))) * (y t 0 ^ 2 + y t 1 ^ 2)) =
            y t 0 ^ 2 + y t 1 ^ 2 := by
          rw [← mul_assoc, mul_one_div_cancel h2τ_pos.ne', one_mul]
        linarith only [hm, hc]
    have hw_tend : Tendsto (fun t ↦ ‖y t 0 • tangentBasis1 p + y t 1 • tangentBasis2 p‖)
        atTop (nhds 0) := by
      let Cw := ‖tangentBasis1 p‖ + ‖tangentBasis2 p‖
      have hlim : Tendsto (fun t ↦ Cw * Real.sqrt (y t 0 ^ 2 + y t 1 ^ 2)) atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul (Real.continuous_sqrt.tendsto 0 |>.comp hy_sq_tend)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
      · filter_upwards with t; exact norm_nonneg _
      · filter_upwards with t
        have hy0_le : |y t 0| ≤ Real.sqrt (y t 0 ^ 2 + y t 1 ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg (y t 1)])
        have hy1_le : |y t 1| ≤ Real.sqrt (y t 0 ^ 2 + y t 1 ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg (y t 0)])
        calc
          ‖y t 0 • tangentBasis1 p + y t 1 • tangentBasis2 p‖
            ≤ ‖y t 0 • tangentBasis1 p‖ + ‖y t 1 • tangentBasis2 p‖ := norm_add_le _ _
          _ = |y t 0| * ‖tangentBasis1 p‖ + |y t 1| * ‖tangentBasis2 p‖ := by
              simp [norm_smul, Real.norm_eq_abs]
          _ ≤ Real.sqrt (y t 0 ^ 2 + y t 1 ^ 2) * ‖tangentBasis1 p‖ +
                Real.sqrt (y t 0 ^ 2 + y t 1 ^ 2) * ‖tangentBasis2 p‖ := by gcongr
          _ = Cw * Real.sqrt (y t 0 ^ 2 + y t 1 ^ 2) := by dsimp [Cw]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw_tend ?_ ?_
    · filter_upwards with t; exact Metric.infDist_nonneg
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      obtain ⟨hVt, hzt⟩ := htrap t ht
      have hzt_in := (hstep t hVt.le hzt.le).1
      have hK_mem : z t 0 • sinkVec1 p ∈ K :=
        ⟨z t 0, ⟨by linarith only [hzt_in.1], by linarith only [hzt_in.2]⟩, rfl⟩
      have hdiff : suslovFlow p t Ω - z t 0 • sinkVec1 p =
          y t 0 • tangentBasis1 p + y t 1 • tangentBasis2 p := by
        rw [← hz_apply t, adaptedCoordEquiv_apply]
        simp only [y]
        abel
      calc
        Metric.infDist (suslovFlow p t Ω) K ≤ dist (suslovFlow p t Ω) (z t 0 • sinkVec1 p) :=
          Metric.infDist_le_dist_of_mem hK_mem
        _ = ‖suslovFlow p t Ω - z t 0 • sinkVec1 p‖ := dist_eq_norm _ _
        _ = ‖y t 0 • tangentBasis1 p + y t 1 • tangentBasis2 p‖ := by rw [hdiff]

end Papers.arxiv_2404_14156
