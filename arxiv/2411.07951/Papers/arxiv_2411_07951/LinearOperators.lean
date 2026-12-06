module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Fernández, María Medina, Angela
   Pistoia, "Blowing-up solutions to competitive critical systems in dimension 3",
   arXiv:2411.07951, https://arxiv.org/abs/2411.07951, DOI: https://doi.org/10.4171/rmi/1597.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07951.AnsatzRegularity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Linearized Operators, Symmetry, `C¹` Regularity, and Hilbert Invertibility Criterion

Linearized operators `L₁*`, `L₂*`, `L₂^{⊥,*}`, and `L_*^⊥` on `\dot{H}^1(ℝ³)`, `X_k`,
`\mathcal{K}_{k,t}^\perp`, and `X_k × \mathcal{K}_{k,t}^\perp`, symmetry, `ContDiffOn ℝ 1`
regularity of `t ↦ L₂*(t)` on `(0, 1 / (2 δ_β))`, and the general Hilbert invertibility criterion
for symmetric bounded-below operators for Fernández–Medina–Pistoia (*Blowing-up solutions to
competitive critical systems in dimension 3*, `arXiv:2411.07951`).

## Main declarations

* `Papers.arxiv_2411_07951.L1StarDotH1`, `L2StarDotH1`, `L1Star`, `L2Star`, `L2PerpStar`,
  `LPerpStar`:
  linearized Yamabe operators on `\dot{H}^1(ℝ³)`, `X_k`, `\mathcal{K}_{k,t}^\perp`, and
  `X_k × \mathcal{K}_{k,t}^\perp`.
* `L1StarDotH1_isSymmetric`, `L2StarDotH1_isSymmetric`, `L1Star_isSymmetric`, `L2Star_isSymmetric`,
  `L2PerpStar_isSymmetric`:
  Hilbert self-adjointness / symmetry of the linearized operators.
* `dL2StarDotH1_dt`, `hasDerivAt_L2StarDotH1`, `contDiffOn_L2StarDotH1`:
  `C¹` dependence and explicit derivative of `t ↦ L₂*(t)` on `Ioo 0 (1 / (2 * deltaBeta β))`.
* `L2PerpStar_diff_mem_span`, `exists_L2PerpStar_diff_eq_smul`,
  `continuousLinearEquiv_of_isSymmetric_of_bound`, `norm_symm_le_of_isSymmetric_of_bound`:
  Lyapunov–Schmidt kernel remainder membership and continuous linear equivalence from symmetry plus
  lower bound.

## Source correspondence

* `FMP-2025-09-17.tex` (`arXiv:2411.07951`):
  * Section 2 (`\eqref{E.systemphipsiDual}`, L755–758, L920–924):
    `L1StarDotH1`, `L2StarDotH1`, `L1Star`, `L2Star`, `L2PerpStar`, `LPerpStar`.
  * Proposition `\ref{P.linear}` & `\ref{P.nonlinear}` (`C^1` dependence on `t`):
    `contDiffOn_L2StarDotH1`, `continuousLinearEquiv_of_isSymmetric_of_bound`.

## Formalization Notes

None in this module (see `SymmetryAndProjections.lean` and `Errata.lean` for `\eqref{E.Kk}`,
`\ref{T.mainResultIntro}`, and `\ref{P.reduction3}`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace
open Topology
open scoped ENNReal NNReal RealInnerProductSpace
open scoped Papers.arxiv_2411_07951

namespace Papers.arxiv_2411_07951

/-! ### 1. `L^{3/2}` Multiplier Action via `(-Δ)⁻¹` -/

private lemma three_halves_ne_top : ENNReal.ofReal (3 / 2 : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top

private lemma fact_one_le_three_halves : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (3 / 2 : ℝ)) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)⟩

private lemma fact_one_le_six_op :
    Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) :=
  ⟨TauCeti.one_le_of_inv_add_eq_inv inv_sobolevConjugate_three⟩

private lemma fact_one_le_dual_op : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
  ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩

private lemma holderTriple_three_halves_six_dual :
    ENNReal.HolderTriple (ENNReal.ofReal (3 / 2 : ℝ))
      (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) (Sobolev.sobolevDualExp 3) := by
  refine ⟨?_⟩
  rw [Sobolev.ofReal_sobolevConjugate_three_two, Sobolev.sobolevDualExp_three,
    ← ENNReal.ofReal_ofNat (n := 6), ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  congr 1; norm_num

private lemma volume_restrict_top_eq :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
      (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) = volume :=
  Measure.restrict_univ

private def castEmb6 :
    let _ := fact_one_le_six_op
    DotH1 →L[ℝ] Lp ℝ (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2))
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
  let _ := fact_one_le_six_op
  (TauCeti.castLpₗᵢ (𝕜 := ℝ) volume_restrict_top_eq).toContinuousLinearEquiv.toContinuousLinearMap
    |>.comp emb6

private lemma castEmb6_apply_ae (v : DotH1) :
    let _ := fact_one_le_six_op
    (castEmb6 v : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume] embVal v := by
  let _ := fact_one_le_six_op
  refine ae_of_all _ fun x ↦ ?_
  dsimp only [castEmb6, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [TauCeti.coeFn_castLpₗᵢ volume_restrict_top_eq (emb6 v) x, embVal_apply]

private def rieszInvMulOp :
    let _ := fact_one_le_three_halves
    Lp ℝ (ENNReal.ofReal (3 / 2 : ℝ)) (volume : Measure (EuclideanSpace ℝ (Fin 3))) →L[ℝ]
      (DotH1 →L[ℝ] DotH1) :=
  let _ := fact_one_le_three_halves
  let _ := fact_one_le_six_op
  let _ := fact_one_le_dual_op
  let _ := holderTriple_three_halves_six_dual
  let E := EuclideanSpace ℝ (Fin 3)
  let H := (ContinuousLinearMap.mul ℝ ℝ).holderL (volume : Measure E)
    (ENNReal.ofReal (3 / 2 : ℝ)) (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2))
    (Sobolev.sobolevDualExp 3)
  let post : (Lp ℝ (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) (volume : Measure E) →L[ℝ]
      Lp ℝ (Sobolev.sobolevDualExp 3) (volume : Measure E)) →L[ℝ]
      (Lp ℝ (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) (volume : Measure E) →L[ℝ] DotH1) :=
    ContinuousLinearMap.compL ℝ
      (Lp ℝ (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) (volume : Measure E))
      (Lp ℝ (Sobolev.sobolevDualExp 3) (volume : Measure E)) DotH1 rieszInv
  let pre : (Lp ℝ (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) (volume : Measure E) →L[ℝ]
      DotH1) →L[ℝ] (DotH1 →L[ℝ] DotH1) :=
    (ContinuousLinearMap.compL ℝ DotH1
      (Lp ℝ (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) (volume : Measure E)) DotH1).flip
      castEmb6
  pre.comp (post.comp H)

private lemma rieszInvMulOp_apply_toLp {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : MemLp g (ENNReal.ofReal (3 / 2 : ℝ)) volume) (φ : DotH1)
    (hf : MemLp (fun x ↦ g x * embVal φ x) (Sobolev.sobolevDualExp 3) volume) :
    let _ := fact_one_le_three_halves
    let _ := fact_one_le_dual_op
    rieszInvMulOp (hg.toLp g) φ = rieszInv (hf.toLp (fun x ↦ g x * embVal φ x)) := by
  let _ := fact_one_le_three_halves
  let _ := fact_one_le_six_op
  let _ := fact_one_le_dual_op
  let _ := holderTriple_three_halves_six_dual
  dsimp only [rieszInvMulOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply]
  congr 1
  apply Lp.ext
  have h_holder : (((ContinuousLinearMap.mul ℝ ℝ).holderL
      (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      (ENNReal.ofReal (3 / 2 : ℝ)) (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2))
      (Sobolev.sobolevDualExp 3)) (hg.toLp g) (castEmb6 φ) :
      EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume]
      fun x ↦ (hg.toLp g : EuclideanSpace ℝ (Fin 3) → ℝ) x *
        (castEmb6 φ : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
    rw [ContinuousLinearMap.holderL_apply_apply]
    exact (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := Sobolev.sobolevDualExp 3)
      (hg.toLp g) (castEmb6 φ)
  filter_upwards [h_holder, hg.coeFn_toLp, castEmb6_apply_ae φ, hf.coeFn_toLp]
    with x hx1 hx2 hx3 hx4
  rw [hx1, hx2, hx3, hx4]

private lemma inner_rieszInvMulOp_toLp {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : MemLp g (ENNReal.ofReal (3 / 2 : ℝ)) volume) (φ w : DotH1) :
    let _ := fact_one_le_three_halves
    ⟪rieszInvMulOp (hg.toLp g) φ, w⟫_ℝ = ∫ x, g x * embVal φ x * embVal w x := by
  let _ := fact_one_le_three_halves
  let _ := fact_one_le_six_op
  let _ := fact_one_le_dual_op
  let _ := holderTriple_three_halves_six_dual
  have hφ6 : MemLp (embVal φ) (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) volume := by
    rw [Sobolev.ofReal_sobolevConjugate_three_two]; exact memLp_embVal φ
  have hprod : MemLp (fun x ↦ g x * embVal φ x) (Sobolev.sobolevDualExp 3) volume :=
    (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin (Sobolev.sobolevDualExp 3) hg hφ6
  rw [rieszInvMulOp_apply_toLp hg φ hprod, inner_rieszInv_toLp hprod w]

private lemma memLp_pow_four_three_halves {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f 6 volume) :
    MemLp (fun x ↦ f x ^ 4) (ENNReal.ofReal (3 / 2 : ℝ)) volume := by
  have hp12 : ENNReal.HolderTriple (6 : ℝ≥0∞) 6 3 := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_ofNat (n := 6), ← ENNReal.ofReal_ofNat (n := 3),
      ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hp23 : ENNReal.HolderTriple (3 : ℝ≥0∞) 6 2 := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_ofNat (n := 3), ← ENNReal.ofReal_ofNat (n := 6),
      ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hp34 : ENNReal.HolderTriple (2 : ℝ≥0∞) 6 (ENNReal.ofReal (3 / 2 : ℝ)) := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_ofNat (n := 6),
      ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    congr 1; norm_num
  have h2 : MemLp (fun x ↦ f x * f x) 3 volume := hf.fun_mul hf
  have h3 : MemLp (fun x ↦ f x * f x * f x) 2 volume := h2.fun_mul hf
  have h4 : MemLp (fun x ↦ f x * f x * f x * f x) (ENNReal.ofReal (3 / 2 : ℝ)) volume :=
    h3.fun_mul hf
  exact h4.ae_eq (ae_of_all _ fun _ ↦ by dsimp only; ring)

private lemma memLp_five_U_pow_four :
    MemLp (fun x ↦ 5 * U x ^ 4) (ENNReal.ofReal (3 / 2 : ℝ)) volume :=
  (memLp_pow_four_three_halves memLp_U).const_mul 5

private lemma memLp_five_V_pow_four {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2) :
    MemLp (fun x ↦ 5 * V k t β x ^ 4) (ENNReal.ofReal (3 / 2 : ℝ)) volume :=
  (memLp_pow_four_three_halves (memLp_V ht hβ)).const_mul 5

/-- Membership of `5 U⁴ embVal φ` in `L^{6/5}(ℝ³)`. -/
theorem memLp_five_U4_embVal (φ : DotH1) :
    MemLp (fun x ↦ 5 * U x ^ 4 * embVal φ x) (Sobolev.sobolevDualExp 3) volume :=
  ((memLp_dual_of_five_memLp_six memLp_U memLp_U memLp_U memLp_U (memLp_embVal φ)).const_mul
    5).ae_eq (ae_of_all _ fun _ ↦ by dsimp only; ring)

/-- Membership of `5 V⁴ embVal ψ` in `L^{6/5}(ℝ³)` for `0 < t`, `β < -√2`. -/
theorem memLp_five_V4_embVal {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (ψ : DotH1) :
    MemLp (fun x ↦ 5 * V k t β x ^ 4 * embVal ψ x) (Sobolev.sobolevDualExp 3) volume :=
  ((memLp_dual_of_five_memLp_six (memLp_V ht hβ) (memLp_V ht hβ) (memLp_V ht hβ)
    (memLp_V ht hβ) (memLp_embVal ψ)).const_mul 5).ae_eq
    (ae_of_all _ fun _ ↦ by dsimp only; ring)

/-! ### 2. Linearized Operators `L₁*`, `L₂*`, `L₂^{⊥,*}`, `L_*^⊥` and Symmetry -/

/-- Linearized Yamabe operator `L₁* φ = φ - (-Δ)⁻¹(5 U⁴ φ)` on `\dot{H}^1(ℝ³)`. -/
def L1StarDotH1 : DotH1 →L[ℝ] DotH1 :=
  let _ := fact_one_le_three_halves
  ContinuousLinearMap.id ℝ DotH1 - rieszInvMulOp (memLp_five_U_pow_four.toLp _)

private lemma L1StarDotH1_def :
    let _ := fact_one_le_three_halves
    L1StarDotH1 =
      ContinuousLinearMap.id ℝ DotH1 - rieszInvMulOp (memLp_five_U_pow_four.toLp _) := by rfl

/-- Evaluation formula `L1StarDotH1 φ = φ - rieszInv (5 U⁴ embVal φ)`. -/
theorem L1StarDotH1_apply (φ : DotH1)
    (hf : MemLp (fun x ↦ 5 * U x ^ 4 * embVal φ x) (Sobolev.sobolevDualExp 3) volume :=
      memLp_five_U4_embVal φ) :
    let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
      ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
    L1StarDotH1 φ = φ - rieszInv (hf.toLp (fun x ↦ 5 * U x ^ 4 * embVal φ x)) := by
  let _ := fact_one_le_three_halves
  let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
    ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
  rw [L1StarDotH1_def, sub_apply, ContinuousLinearMap.id_apply,
    rieszInvMulOp_apply_toLp memLp_five_U_pow_four φ hf]

/-- Inner product formula `⟪L1StarDotH1 φ, w⟫ = ⟪φ, w⟫ - 5 ∫ U⁴ embVal φ embVal w`. -/
theorem inner_L1StarDotH1 (φ w : DotH1) :
    ⟪L1StarDotH1 φ, w⟫_ℝ = ⟪φ, w⟫_ℝ - 5 * ∫ x, U x ^ 4 * embVal φ x * embVal w x := by
  let _ := fact_one_le_three_halves
  rw [L1StarDotH1_def, sub_apply, ContinuousLinearMap.id_apply,
    inner_sub_left, inner_rieszInvMulOp_toLp memLp_five_U_pow_four φ w, ← integral_const_mul]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

/-- `L1StarDotH1` is symmetric on `\dot{H}^1(ℝ³)`. -/
theorem L1StarDotH1_isSymmetric : (L1StarDotH1 : DotH1 →ₗ[ℝ] DotH1).IsSymmetric := fun φ w ↦ by
  change ⟪L1StarDotH1 φ, w⟫_ℝ = ⟪φ, L1StarDotH1 w⟫_ℝ
  rw [inner_L1StarDotH1]
  conv_rhs => rw [real_inner_comm, inner_L1StarDotH1, real_inner_comm]
  congr 2
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

private def V4Lp (k : ℕ) (t β : ℝ) :
    let _ := fact_one_le_three_halves
    Lp ℝ (ENNReal.ofReal (3 / 2 : ℝ)) (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
  if ht : 0 < t then
    if hβ : β < -Real.sqrt 2 then (memLp_five_V_pow_four ht hβ).toLp (fun x ↦ 5 * V k t β x ^ 4)
    else 0
  else 0

/-- Linearized Yamabe operator `L₂* ψ = ψ - (-Δ)⁻¹(5 V⁴ ψ)` around `V(t)` on `\dot{H}^1(ℝ³)`. -/
def L2StarDotH1 (k : ℕ) (t β : ℝ) : DotH1 →L[ℝ] DotH1 :=
  let _ := fact_one_le_three_halves
  ContinuousLinearMap.id ℝ DotH1 - rieszInvMulOp (V4Lp k t β)

private lemma L2StarDotH1_def (k : ℕ) (t β : ℝ) :
    L2StarDotH1 k t β =
      if ht : 0 < t then
        if hβ : β < -Real.sqrt 2 then
          let _ := fact_one_le_three_halves
          ContinuousLinearMap.id ℝ DotH1 -
            rieszInvMulOp ((memLp_five_V_pow_four ht hβ).toLp (fun x ↦ 5 * V k t β x ^ 4))
        else ContinuousLinearMap.id ℝ DotH1
      else ContinuousLinearMap.id ℝ DotH1 := by
  let _ := fact_one_le_three_halves
  dsimp only [L2StarDotH1, V4Lp]
  split_ifs <;> simp

/-- Evaluation formula `L2StarDotH1 k t β ψ = ψ - rieszInv (5 V⁴ embVal ψ)` for
`t > 0`, `β < -√2`. -/
theorem L2StarDotH1_apply {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2) (ψ : DotH1)
    (hf : MemLp (fun x ↦ 5 * V k t β x ^ 4 * embVal ψ x) (Sobolev.sobolevDualExp 3) volume :=
      memLp_five_V4_embVal ht hβ ψ) :
    let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
      ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
    L2StarDotH1 k t β ψ = ψ - rieszInv (hf.toLp (fun x ↦ 5 * V k t β x ^ 4 * embVal ψ x)) := by
  let _ := fact_one_le_three_halves
  let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
    ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
  rw [L2StarDotH1_def, dite_eq_left_of_eq_true (eq_true ht),
    dite_eq_left_of_eq_true (eq_true hβ), sub_apply,
    ContinuousLinearMap.id_apply, rieszInvMulOp_apply_toLp (memLp_five_V_pow_four ht hβ) ψ hf]

/-- Inner product formula `⟪L2StarDotH1 k t β ψ, w⟫ = ⟪ψ, w⟫ - 5 ∫ V⁴ embVal ψ embVal w`. -/
theorem inner_L2StarDotH1 {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (ψ w : DotH1) :
    ⟪L2StarDotH1 k t β ψ, w⟫_ℝ =
      ⟪ψ, w⟫_ℝ - 5 * ∫ x, V k t β x ^ 4 * embVal ψ x * embVal w x := by
  let _ := fact_one_le_three_halves
  rw [L2StarDotH1_def, dite_eq_left_of_eq_true (eq_true ht),
    dite_eq_left_of_eq_true (eq_true hβ), sub_apply,
    ContinuousLinearMap.id_apply, inner_sub_left,
    inner_rieszInvMulOp_toLp (memLp_five_V_pow_four ht hβ) ψ w, ← integral_const_mul]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

/-- `L2StarDotH1 k t β` is symmetric on `\dot{H}^1(ℝ³)` for all `k, t, β`. -/
theorem L2StarDotH1_isSymmetric (k : ℕ) (t β : ℝ) :
    (L2StarDotH1 k t β : DotH1 →ₗ[ℝ] DotH1).IsSymmetric := fun ψ w ↦ by
  change ⟪L2StarDotH1 k t β ψ, w⟫_ℝ = ⟪ψ, L2StarDotH1 k t β w⟫_ℝ
  by_cases ht : 0 < t
  · by_cases hβ : β < -Real.sqrt 2
    · rw [inner_L2StarDotH1 ht hβ]
      conv_rhs => rw [real_inner_comm, inner_L2StarDotH1 ht hβ, real_inner_comm]
      congr 2
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    · rw [L2StarDotH1_def, dite_eq_left_of_eq_true (eq_true ht),
        dite_eq_right_iff.mpr (fun h ↦ absurd h hβ)]
      rfl
  · rw [L2StarDotH1_def, dite_eq_right_iff.mpr (fun h ↦ absurd h ht)]
    rfl

/-- `L1StarDotH1` preserves the symmetry subspace `Xk k`. -/
theorem L1StarDotH1_mem_Xk {k : ℕ} {φ : DotH1} (hφ : φ ∈ Xk k) : L1StarDotH1 φ ∈ Xk k := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
    ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
  rw [L1StarDotH1_apply φ]
  refine (Xk k).sub_mem hφ ?_
  have hmem : MemLp (fun x ↦ 5 * embVal U_D1p0 x ^ 4 * embVal φ x)
      (Sobolev.sobolevDualExp 3) volume :=
    ((memLp_dual_of_five_memLp_six (memLp_embVal U_D1p0) (memLp_embVal U_D1p0)
      (memLp_embVal U_D1p0) (memLp_embVal U_D1p0) (memLp_embVal φ)).const_mul 5).ae_eq
      (ae_of_all _ fun _ ↦ by dsimp only; ring)
  have hcongr : (memLp_five_U4_embVal φ).toLp (fun x ↦ 5 * U x ^ 4 * embVal φ x) =
      hmem.toLp (fun x ↦ 5 * embVal U_D1p0 x ^ 4 * embVal φ x) := by
    apply MemLp.toLp_congr
    filter_upwards [embVal_U_D1p0_ae] with x hx
    rw [hx]
  rw [hcongr]
  exact rieszInv_linearized_mem_Xk (U_D1p0_mem_Xk k) hφ hmem

/-- `L2StarDotH1 k t β` preserves `Xk k` whenever `2 ≤ k`, `0 < t`, `β < -√2`, and `t δ_β ≤ 1`. -/
theorem L2StarDotH1_mem_Xk {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (htδ : t * deltaBeta β ≤ 1) {ψ : DotH1} (hψ : ψ ∈ Xk k) : L2StarDotH1 k t β ψ ∈ Xk k := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
    ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
  rw [L2StarDotH1_apply ht hβ ψ]
  refine (Xk k).sub_mem hψ ?_
  have hmem : MemLp (fun x ↦ 5 * embVal (VD1p0 k t β) x ^ 4 * embVal ψ x)
      (Sobolev.sobolevDualExp 3) volume :=
    ((memLp_dual_of_five_memLp_six (memLp_embVal (VD1p0 k t β)) (memLp_embVal (VD1p0 k t β))
      (memLp_embVal (VD1p0 k t β)) (memLp_embVal (VD1p0 k t β)) (memLp_embVal ψ)).const_mul
      5).ae_eq (ae_of_all _ fun _ ↦ by dsimp only; ring)
  have hcongr : (memLp_five_V4_embVal ht hβ ψ).toLp (fun x ↦ 5 * V k t β x ^ 4 * embVal ψ x) =
      hmem.toLp (fun x ↦ 5 * embVal (VD1p0 k t β) x ^ 4 * embVal ψ x) := by
    apply MemLp.toLp_congr
    filter_upwards [embVal_VD1p0_ae ht hβ] with x hx
    rw [hx]
  rw [hcongr]
  exact rieszInv_linearized_mem_Xk (VD1p0_mem_Xk hk ht hβ htδ) hψ hmem

/-- Restriction `L₁* : X_k →L[ℝ] X_k` of `L1StarDotH1`. -/
def L1Star (k : ℕ) : Xk k →L[ℝ] Xk k :=
  ContinuousLinearMap.codRestrict (L1StarDotH1.comp (Xk k).subtypeL) (Xk k)
    fun φ ↦ L1StarDotH1_mem_Xk φ.prop

/-- Coercion of `L1Star k φ` to `\dot{H}^1(ℝ³)` equals `L1StarDotH1 (φ : DotH1)`. -/
@[simp]
theorem L1Star_apply (k : ℕ) (φ : Xk k) : (L1Star k φ : DotH1) = L1StarDotH1 (φ : DotH1) := by
  rfl

/-- `L1Star k` is symmetric on `Xk k`. -/
theorem L1Star_isSymmetric (k : ℕ) : (L1Star k : Xk k →ₗ[ℝ] Xk k).IsSymmetric := fun φ ψ ↦ by
  change ⟪(L1Star k φ : DotH1), (ψ : DotH1)⟫_ℝ = ⟪(φ : DotH1), (L1Star k ψ : DotH1)⟫_ℝ
  rw [L1Star_apply, L1Star_apply]
  exact L1StarDotH1_isSymmetric (φ : DotH1) (ψ : DotH1)

/-- Restriction `L₂* : X_k →L[ℝ] X_k` of `L2StarDotH1 k t β`. -/
def L2Star (k : ℕ) (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (htδ : t * deltaBeta β ≤ 1) : Xk k →L[ℝ] Xk k :=
  ContinuousLinearMap.codRestrict ((L2StarDotH1 k t β).comp (Xk k).subtypeL) (Xk k)
    fun ψ ↦ L2StarDotH1_mem_Xk hk ht hβ htδ ψ.prop

/-- Coercion of `L2Star k ... ψ` to `\dot{H}^1(ℝ³)` equals `L2StarDotH1 k t β (ψ : DotH1)`. -/
@[simp]
theorem L2Star_apply {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (htδ : t * deltaBeta β ≤ 1) (ψ : Xk k) :
    (L2Star k hk ht hβ htδ ψ : DotH1) = L2StarDotH1 k t β (ψ : DotH1) := by rfl

/-- `L2Star` is symmetric on `Xk k`. -/
theorem L2Star_isSymmetric {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β ≤ 1) :
    (L2Star k hk ht hβ htδ : Xk k →ₗ[ℝ] Xk k).IsSymmetric := fun φ ψ ↦ by
  change ⟪(L2Star k hk ht hβ htδ φ : DotH1), (ψ : DotH1)⟫_ℝ =
    ⟪(φ : DotH1), (L2Star k hk ht hβ htδ ψ : DotH1)⟫_ℝ
  rw [L2Star_apply, L2Star_apply]
  exact L2StarDotH1_isSymmetric k t β (φ : DotH1) (ψ : DotH1)

/-- Projected linearized operator `L₂^{⊥,*} := Π^⊥ L₂*` on `\mathcal{K}_{k,t}^⊥`. -/
def L2PerpStar (k : ℕ) (_hk : 2 ≤ k) {t β : ℝ} (_ht : 0 < t) (_hβ : β < -Real.sqrt 2)
    (_htδ : t * deltaBeta β ≤ 1) : KktPerp k t β →L[ℝ] KktPerp k t β :=
  (KktPerp k t β).orthogonalProjectionOnto.comp ((L2StarDotH1 k t β).comp (KktPerp k t β).subtypeL)

/-- Coercion of `L2PerpStar ... ψ` as `(KktPerp k t β).starProjection (L2StarDotH1 ... ψ)`. -/
@[simp]
theorem L2PerpStar_apply_coe {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β ≤ 1) (ψ : KktPerp k t β) :
    (L2PerpStar k hk ht hβ htδ ψ : DotH1) =
      (KktPerp k t β).starProjection (L2StarDotH1 k t β (ψ : DotH1)) := by
  dsimp only [L2PerpStar, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  exact (KktPerp k t β).coe_orthogonalProjectionOnto_apply (L2StarDotH1 k t β (ψ : DotH1))

/-- Inner product identity `⟪L2PerpStar ... ψ, w⟫ = ⟪L2StarDotH1 k t β ψ, w⟫` on `KktPerp`. -/
theorem inner_L2PerpStar {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (htδ : t * deltaBeta β ≤ 1) (ψ w : KktPerp k t β) :
    ⟪L2PerpStar k hk ht hβ htδ ψ, w⟫_ℝ = ⟪L2StarDotH1 k t β (ψ : DotH1), (w : DotH1)⟫_ℝ := by
  change ⟪(L2PerpStar k hk ht hβ htδ ψ : DotH1), (w : DotH1)⟫_ℝ = _
  rw [L2PerpStar_apply_coe]
  have horth := Submodule.starProjection_inner_eq_zero (L2StarDotH1 k t β (ψ : DotH1))
    (w : DotH1) w.prop
  rw [inner_sub_left] at horth
  linarith

/-- `L2PerpStar` is symmetric on `KktPerp k t β`. -/
theorem L2PerpStar_isSymmetric {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β ≤ 1) :
    (L2PerpStar k hk ht hβ htδ : KktPerp k t β →ₗ[ℝ] KktPerp k t β).IsSymmetric := fun φ ψ ↦ by
  change ⟪L2PerpStar k hk ht hβ htδ φ, ψ⟫_ℝ = ⟪φ, L2PerpStar k hk ht hβ htδ ψ⟫_ℝ
  rw [inner_L2PerpStar]
  conv_rhs => rw [real_inner_comm, inner_L2PerpStar, real_inner_comm]
  exact L2StarDotH1_isSymmetric k t β (φ : DotH1) (ψ : DotH1)

private lemma KktPerp_eq_span_orthogonal_inf (k : ℕ) (t β : ℝ) :
    KktPerp k t β =
      (Submodule.span ℝ {(Xk k).starProjection (ZktD1p0 k t β)})ᗮ ⊓ Xk k := by
  ext u
  rw [mem_KktPerp_iff, Submodule.mem_inf, Submodule.mem_orthogonal]
  constructor
  · rintro ⟨hu_Xk, horth⟩
    refine ⟨fun w hw ↦ ?_, hu_Xk⟩
    rw [Submodule.mem_span_singleton] at hw
    rcases hw with ⟨c, rfl⟩
    have hdiff := Submodule.starProjection_inner_eq_zero (ZktD1p0 k t β) u hu_Xk
    rw [inner_sub_left] at hdiff
    rw [real_inner_comm] at horth
    rw [real_inner_smul_left]
    have hproj : ⟪(Xk k).starProjection (ZktD1p0 k t β), u⟫_ℝ = 0 := by linarith
    rw [hproj, mul_zero]
  · rintro ⟨horth, hu_Xk⟩
    refine ⟨hu_Xk, ?_⟩
    have hp := horth ((Xk k).starProjection (ZktD1p0 k t β)) (Submodule.subset_span rfl)
    have hdiff := Submodule.starProjection_inner_eq_zero (ZktD1p0 k t β) u hu_Xk
    rw [inner_sub_left] at hdiff
    rw [real_inner_comm]
    linarith

/-- Kernel remainder `L₂* ψ - L₂^{⊥,*} ψ` lies in `span {P_{X_k}(Z_{k,t})}`. -/
theorem L2PerpStar_diff_mem_span {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β ≤ 1) (ψ : KktPerp k t β) :
    L2StarDotH1 k t β (ψ : DotH1) - (L2PerpStar k hk ht hβ htδ ψ : DotH1) ∈
      Submodule.span ℝ {(Xk k).starProjection (ZktD1p0 k t β)} := by
  let S : Submodule ℝ DotH1 := Submodule.span ℝ {(Xk k).starProjection (ZktD1p0 k t β)}
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)
  have hS_le : S ≤ Xk k := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.starProjection_apply_mem (Xk k) _
  have hXk : L2StarDotH1 k t β (ψ : DotH1) ∈ Xk k :=
    L2StarDotH1_mem_Xk hk ht hβ htδ (KktPerp_le_Xk k t β ψ.prop)
  have hmem_Xk : L2StarDotH1 k t β (ψ : DotH1) - (L2PerpStar k hk ht hβ htδ ψ : DotH1) ∈ Xk k :=
    (Xk k).sub_mem hXk (KktPerp_le_Xk k t β (L2PerpStar k hk ht hβ htδ ψ).prop)
  have hmem_orth : L2StarDotH1 k t β (ψ : DotH1) - (L2PerpStar k hk ht hβ htδ ψ : DotH1) ∈
      (KktPerp k t β)ᗮ := by
    rw [L2PerpStar_apply_coe]
    exact Submodule.sub_starProjection_mem_orthogonal (L2StarDotH1 k t β (ψ : DotH1))
  have hEq : (KktPerp k t β)ᗮ ⊓ Xk k = S := by
    rw [KktPerp_eq_span_orthogonal_inf]
    exact Submodule.orthogonal_inf_orthogonal_inf_of_le hS_le
  have hmem_inf : L2StarDotH1 k t β (ψ : DotH1) - (L2PerpStar k hk ht hβ htδ ψ : DotH1) ∈
      (KktPerp k t β)ᗮ ⊓ Xk k := ⟨hmem_orth, hmem_Xk⟩
  rwa [hEq] at hmem_inf

/-- Scalar multiplier form: `L₂* ψ - L₂^{⊥,*} ψ = c • P_{X_k}(Z_{k,t})` for some `c : ℝ`. -/
theorem exists_L2PerpStar_diff_eq_smul {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β ≤ 1) (ψ : KktPerp k t β) :
    ∃ c : ℝ, L2StarDotH1 k t β (ψ : DotH1) - (L2PerpStar k hk ht hβ htδ ψ : DotH1) =
      c • (Xk k).starProjection (ZktD1p0 k t β) := by
  have hmem := Submodule.mem_span_singleton.mp (L2PerpStar_diff_mem_span hk ht hβ htδ ψ)
  exact hmem.imp fun _ hc ↦ hc.symm

/-- Block-diagonal projected operator `L_*^⊥(φ, ψ) = (L₁* φ, L₂^{⊥,*} ψ)` on
`X_k × \mathcal{K}_{k,t}^⊥`. -/
def LPerpStar (k : ℕ) (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (htδ : t * deltaBeta β ≤ 1) :
    (Xk k × KktPerp k t β) →L[ℝ] (Xk k × KktPerp k t β) :=
  ((L1Star k).comp (ContinuousLinearMap.fst ℝ (Xk k) (KktPerp k t β))).prod
    ((L2PerpStar k hk ht hβ htδ).comp (ContinuousLinearMap.snd ℝ (Xk k) (KktPerp k t β)))

/-- Evaluation formula `LPerpStar ... (φ, ψ) = (L1Star k φ, L2PerpStar ... ψ)`. -/
@[simp]
theorem LPerpStar_apply {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (htδ : t * deltaBeta β ≤ 1) (p : Xk k × KktPerp k t β) :
    LPerpStar k hk ht hβ htδ p = (L1Star k p.1, L2PerpStar k hk ht hβ htδ p.2) := by rfl

/-! ### 3. `C¹` Regularity of `t ↦ L₂*(t)` on `(0, 1 / (2 δ_β))` -/

private lemma hasDerivAt_toLp_three_halves {f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} {t₀ : ℝ}
    [∀ t, Decidable (MemLp (f t) (ENNReal.ofReal (3 / 2 : ℝ)) volume)]
    (hf : ∀ᶠ t in 𝓝[≠] t₀, MemLp (f t) (ENNReal.ofReal (3 / 2 : ℝ)) volume)
    (hg : MemLp g (ENNReal.ofReal (3 / 2 : ℝ)) volume)
    (h_eLp : Tendsto (fun t ↦ eLpNorm (fun x ↦ (t - t₀)⁻¹ * (f t x - f t₀ x) - g x)
        (ENNReal.ofReal (3 / 2 : ℝ)) volume) (𝓝[≠] t₀) (𝓝 0))
    (hf₀ : MemLp (f t₀) (ENNReal.ofReal (3 / 2 : ℝ)) volume) :
    let _ := fact_one_le_three_halves
    HasDerivAt
      (fun t ↦ if ht : MemLp (f t) (ENNReal.ofReal (3 / 2 : ℝ)) volume then ht.toLp (f t) else 0)
      (hg.toLp g) t₀ := by
  let _ := fact_one_le_three_halves
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  have h_toReal : Tendsto (fun t ↦ (eLpNorm (fun x ↦ (t - t₀)⁻¹ * (f t x - f t₀ x) - g x)
      (ENNReal.ofReal (3 / 2 : ℝ)) volume).toReal) (𝓝[≠] t₀) (𝓝 0) := by
    have hcomp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h_eLp
    simpa only [Function.comp_def, ENNReal.toReal_zero] using hcomp
  filter_upwards [hf, (Metric.tendsto_nhds.mp h_toReal) ε hε] with t hft hlt
  have hdiff : MemLp (fun x ↦ (t - t₀)⁻¹ * (f t x - f t₀ x) - g x)
      (ENNReal.ofReal (3 / 2 : ℝ)) volume :=
    ((hft.sub hf₀).const_mul (t - t₀)⁻¹).sub hg
  have h_eq : slope
      (fun s ↦ if hs : MemLp (f s) (ENNReal.ofReal (3 / 2 : ℝ)) volume then hs.toLp (f s) else 0)
      t₀ t - hg.toLp g =
      hdiff.toLp (fun x ↦ (t - t₀)⁻¹ * (f t x - f t₀ x) - g x) := by
    rw [slope_def_module, dite_eq_left_of_eq_true (eq_true hft),
      dite_eq_left_of_eq_true (eq_true hf₀),
      ← MemLp.toLp_sub hft hf₀, ← MemLp.toLp_const_smul (t - t₀)⁻¹ (hft.sub hf₀),
      ← MemLp.toLp_sub]
    rfl
  rw [dist_eq_norm, h_eq, Lp.norm_toLp]
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] using hlt

private lemma continuousAt_toLp_three_halves {f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {t₀ : ℝ} {bound : EuclideanSpace ℝ (Fin 3) → ℝ}
    [∀ t, Decidable (MemLp (f t) (ENNReal.ofReal (3 / 2 : ℝ)) volume)]
    (hb : MemLp bound (ENNReal.ofReal (3 / 2 : ℝ)) volume)
    (hf : ∀ᶠ t in 𝓝 t₀, MemLp (f t) (ENNReal.ofReal (3 / 2 : ℝ)) volume)
    (hf₀ : MemLp (f t₀) (ENNReal.ofReal (3 / 2 : ℝ)) volume)
    {C : ℝ≥0} (hbd : ∀ᶠ t in 𝓝 t₀, ∀ x, |f t x - f t₀ x| ≤ (C : ℝ) * |bound x|)
    (hlim : ∀ x, Tendsto (fun t ↦ f t x) (𝓝 t₀) (𝓝 (f t₀ x))) :
    let _ := fact_one_le_three_halves
    ContinuousAt
      (fun t ↦ if ht : MemLp (f t) (ENNReal.ofReal (3 / 2 : ℝ)) volume then ht.toLp (f t) else 0)
      t₀ := by
  let _ := fact_one_le_three_halves
  have h_eLp := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (m := volume) (l := 𝓝 t₀)
    three_halves_ne_top (f := f) (g := f t₀) (hf.mono fun _ ht ↦ ht.aestronglyMeasurable) hb
    (C := C) (hbd.mono fun _ h ↦ ae_of_all _ fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal (h x))
    (ae_of_all _ hlim)
  have h_toReal : Tendsto
      (fun t ↦ (eLpNorm (f t - f t₀) (ENNReal.ofReal (3 / 2 : ℝ)) volume).toReal)
      (𝓝 t₀) (𝓝 0) := by
    have hcomp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h_eLp
    simpa only [Function.comp_def, ENNReal.toReal_zero] using hcomp
  rw [ContinuousAt, dite_eq_left_of_eq_true (eq_true hf₀), Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hf, (Metric.tendsto_nhds.mp h_toReal) ε hε] with t hft hlt
  rw [dite_eq_left_of_eq_true (eq_true hft), dist_eq_norm, ← MemLp.toLp_sub hft hf₀, Lp.norm_toLp]
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] using hlt

private lemma abs_dV_dt_le {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (htδ : t * deltaBeta β ≤ 1 / 2) (x : EuclideanSpace ℝ (Fin 3)) :
    |dV_dt k t β x| ≤ (1 / 2 * t⁻¹ + 4 / 3 * deltaBeta β) * V k t β x := by
  rw [dV_dt_def, V_def, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
    abs_dUtj_dt_le ht hβ htδ j x)

private lemma V_le_mul_V_of_mem_Icc {k : ℕ} {β c d t t₀ : ℝ} (hc : 0 < c)
    (hβ : β < -Real.sqrt 2) (hdδ : d * deltaBeta β ≤ 1 / 2)
    (ht : t ∈ Icc c d) (ht₀ : t₀ ∈ Icc c d) (x : EuclideanSpace ℝ (Fin 3)) :
    V k t β x ≤ 2 * (d / c) ^ (3 / 2 : ℝ) * V k t₀ β x := by
  rw [V_def, V_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ Utj_le_mul_Utj_of_mem_Icc hc hβ hdδ ht ht₀ j x

private lemma hasDerivAt_V {k : ℕ} {t₀ β : ℝ} (ht₀ : 0 < t₀) (hβ : β < -Real.sqrt 2)
    (htδ : t₀ * deltaBeta β < 1) (x : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t ↦ V k t β x) (dV_dt k t₀ β x) t₀ := by
  simp_rw [V_def, dV_dt_def]
  exact HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_Utj k ht₀ hβ htδ j x

private lemma measurable_dUtj_dt (k : ℕ) (t β : ℝ) (j : Fin k) :
    Measurable (dUtj_dt k t β j) := by
  have hZ : Measurable (Z0tj k t β j) := by
    have : Z0tj k t β j = fun x ↦ (t * deltaBeta β) ^ (-(1 / 2 : ℝ)) *
        Z0 ((t * deltaBeta β)⁻¹ • (x - xi k t β j)) := funext fun x ↦ by
      rw [Z0tj_def, Z0Bubble_def]
    rw [this]; simp_rw [Z0_def]; fun_prop
  have hinner : Measurable fun x : EuclideanSpace ℝ (Fin 3) ↦
      ⟪x - xi k t β j, xi k t β j⟫_ℝ :=
    ((continuous_id.sub continuous_const).inner continuous_const).measurable
  have hd : dUtj_dt k t β j = fun x ↦
      t⁻¹ * Z0tj k t β j x -
        (3 : ℝ) ^ (1 / 4 : ℝ) * (t * deltaBeta β) ^ (3 / 2 : ℝ) * deltaBeta β /
          (1 - t ^ 2 * deltaBeta β ^ 2) * ⟪x - xi k t β j, xi k t β j⟫_ℝ /
          (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (3 / 2 : ℝ) :=
    funext (dUtj_dt_def k t β j)
  rw [hd]; fun_prop

private lemma memLp_twenty_V3_dV {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (htδ : t * deltaBeta β ≤ 1 / 2) :
    MemLp (fun x ↦ 20 * V k t β x ^ 3 * dV_dt k t β x)
      (ENNReal.ofReal (3 / 2 : ℝ)) volume := by
  have hmeas : AEStronglyMeasurable (fun x ↦ 20 * V k t β x ^ 3 * dV_dt k t β x) volume := by
    have hV := measurable_V k t β
    have hdV : Measurable (dV_dt k t β) := by
      have : dV_dt k t β = fun x ↦ ∑ j : Fin k, dUtj_dt k t β j x := funext (dV_dt_def k t β)
      rw [this]; exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_dUtj_dt k t β j
    exact ((measurable_const.mul (hV.pow_const 3)).mul hdV).aestronglyMeasurable
  have hdom := (memLp_pow_four_three_halves (memLp_V (k := k) ht hβ)).const_mul
    (20 * (1 / 2 * t⁻¹ + 4 / 3 * deltaBeta β))
  refine hdom.mono hmeas (ae_of_all _ fun x ↦ ?_)
  have hV_nn := V_nonneg ht.le hβ (k := k) x
  have hδ := deltaBeta_pos hβ
  have hC_nn : 0 ≤ 20 * (1 / 2 * t⁻¹ + 4 / 3 * deltaBeta β) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 20), abs_of_nonneg (pow_nonneg hV_nn 3),
    abs_mul, abs_of_nonneg hC_nn, abs_of_nonneg (pow_nonneg hV_nn 4)]
  calc 20 * V k t β x ^ 3 * |dV_dt k t β x|
      ≤ 20 * V k t β x ^ 3 * ((1 / 2 * t⁻¹ + 4 / 3 * deltaBeta β) * V k t β x) := by
        gcongr; exact abs_dV_dt_le ht hβ htδ x
    _ = 20 * (1 / 2 * t⁻¹ + 4 / 3 * deltaBeta β) * V k t β x ^ 4 := by ring

/-- Membership of `20 V³ (dV_dt) embVal ψ` in `L^{6/5}(ℝ³)`. -/
theorem memLp_twenty_V3_dV_embVal {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (htδ : t * deltaBeta β ≤ 1 / 2) (ψ : DotH1) :
    MemLp (fun x ↦ 20 * V k t β x ^ 3 * dV_dt k t β x * embVal ψ x)
      (Sobolev.sobolevDualExp 3) volume := by
  let _ := fact_one_le_three_halves
  let _ := fact_one_le_six_op
  let _ := fact_one_le_dual_op
  let _ := holderTriple_three_halves_six_dual
  have hψ6 : MemLp (embVal ψ) (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) volume := by
    rw [Sobolev.ofReal_sobolevConjugate_three_two]; exact memLp_embVal ψ
  exact (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin (Sobolev.sobolevDualExp 3)
    (memLp_twenty_V3_dV ht hβ htδ) hψ6

private lemma continuous_pt_Utj_lo {k : ℕ} {β : ℝ} (hβ : β < -Real.sqrt 2) (j : Fin k)
    (x : EuclideanSpace ℝ (Fin 3)) {t₀ : ℝ} (ht₀ : 0 < t₀) (htδ : t₀ * deltaBeta β < 1) :
    ContinuousAt (fun t ↦ Utj k t β j x) t₀ :=
  (hasDerivAt_Utj k ht₀ hβ htδ j x).continuousAt

private lemma continuous_pt_dUtj_dt_lo {k : ℕ} {β : ℝ} (hβ : β < -Real.sqrt 2) (j : Fin k)
    (x : EuclideanSpace ℝ (Fin 3)) {t₀ : ℝ} (ht₀ : 0 < t₀) (htδ : t₀ * deltaBeta β < 1) :
    ContinuousAt (fun t ↦ dUtj_dt k t β j x) t₀ := by
  have hZ := (hasDerivAt_Z0tj k ht₀ hβ htδ j x).continuousAt
  have h1 : ContinuousAt (fun t ↦ t⁻¹ * Z0tj k t β j x) t₀ :=
    (continuousAt_id.inv₀ ht₀.ne').fun_mul hZ
  have h_r : ContinuousAt (fun t ↦ rScale t β) t₀ := by
    simp_rw [rScale_def]
    exact (continuousAt_const.fun_sub
      ((continuousAt_id.fun_pow 2).fun_mul continuousAt_const)).sqrt
  have h_xi : ContinuousAt (fun t ↦ xi k t β j) t₀ := by
    simp_rw [xi_eq_rScale_smul_eDir]; exact h_r.fun_smul continuousAt_const
  have hs_ne : t₀ ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t₀ β j‖ ^ 2 ≠ 0 :=
    (sDistSq_pos ht₀ hβ j x).ne'
  have h_1ne : 1 - t₀ ^ 2 * deltaBeta β ^ 2 ≠ 0 := by
    have := mul_pos ht₀ (deltaBeta_pos hβ); nlinarith
  have h_s : ContinuousAt (fun t ↦ t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) t₀ :=
    ((continuousAt_id.fun_pow 2).fun_mul continuousAt_const).fun_add
      (((continuousAt_const.fun_sub h_xi).norm).fun_pow 2)
  have h_in : ContinuousAt (fun t ↦ ⟪x - xi k t β j, xi k t β j⟫_ℝ) t₀ :=
    (continuousAt_const.fun_sub h_xi).inner h_xi
  have h_num : ContinuousAt
      (fun t ↦ (3 : ℝ) ^ (1 / 4 : ℝ) * (t * deltaBeta β) ^ (3 / 2 : ℝ) * deltaBeta β /
        (1 - t ^ 2 * deltaBeta β ^ 2) * ⟪x - xi k t β j, xi k t β j⟫_ℝ) t₀ := by
    have h_td : (t₀ * deltaBeta β) ≠ 0 := (mul_pos ht₀ (deltaBeta_pos hβ)).ne'
    have hr1 : ContinuousAt (fun t ↦ (t * deltaBeta β) ^ (3 / 2 : ℝ)) t₀ :=
      (continuousAt_id.fun_mul continuousAt_const).rpow_const (Or.inl h_td)
    have hq : ContinuousAt
        (fun t ↦ (3 : ℝ) ^ (1 / 4 : ℝ) * (t * deltaBeta β) ^ (3 / 2 : ℝ) * deltaBeta β /
          (1 - t ^ 2 * deltaBeta β ^ 2)) t₀ :=
      ContinuousAt.div ((continuousAt_const.fun_mul hr1).fun_mul continuousAt_const)
        (continuousAt_const.fun_sub ((continuousAt_id.fun_pow 2).fun_mul continuousAt_const))
        h_1ne
    exact hq.fun_mul h_in
  have h_den : ContinuousAt
      (fun t ↦ (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (3 / 2 : ℝ)) t₀ :=
    h_s.rpow_const (Or.inl hs_ne)
  have h_quot : ContinuousAt
      (fun t ↦ ((3 : ℝ) ^ (1 / 4 : ℝ) * (t * deltaBeta β) ^ (3 / 2 : ℝ) * deltaBeta β /
          (1 - t ^ 2 * deltaBeta β ^ 2) * ⟪x - xi k t β j, xi k t β j⟫_ℝ) /
        (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (3 / 2 : ℝ)) t₀ :=
    ContinuousAt.div h_num h_den (Real.rpow_pos_of_pos (sDistSq_pos ht₀ hβ j x) _).ne'
  simpa only [dUtj_dt_def] using h1.fun_sub h_quot

private lemma continuousAt_sum_finset_lo {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) {f : ι → ℝ → M} {t₀ : ℝ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) t₀) :
    ContinuousAt (fun t ↦ ∑ i ∈ s, f i t) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuousAt_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def dV4Lp_dt (k : ℕ) (t β : ℝ) :
    let _ := fact_one_le_three_halves
    Lp ℝ (ENNReal.ofReal (3 / 2 : ℝ)) (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
  if ht : 0 < t then
    if hβ : β < -Real.sqrt 2 then
      if htδ : t * deltaBeta β ≤ 1 / 2 then
        (memLp_twenty_V3_dV ht hβ htδ).toLp (fun x ↦ 20 * V k t β x ^ 3 * dV_dt k t β x)
      else 0
    else 0
  else 0

private lemma hasDerivAt_V4Lp {k : ℕ} {t₀ β : ℝ} (ht₀ : 0 < t₀) (hβ : β < -Real.sqrt 2)
    (htδ : t₀ * deltaBeta β < 1 / 2) :
    let _ := fact_one_le_three_halves
    HasDerivAt (fun t ↦ V4Lp k t β) (dV4Lp_dt k t₀ β) t₀ := by
  classical
  let _ := fact_one_le_three_halves
  have hδ := deltaBeta_pos hβ
  let c : ℝ := t₀ / 2
  let d : ℝ := min (3 * t₀ / 2) (1 / (2 * deltaBeta β))
  have hc : 0 < c := by positivity
  have h_td_lim : t₀ < 1 / (2 * deltaBeta β) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have hd_gt : t₀ < d := lt_min (by linarith) h_td_lim
  have hc_lt : c < t₀ := by dsimp only [c]; linarith
  have hdδ : d * deltaBeta β ≤ 1 / 2 := by
    calc d * deltaBeta β ≤ (1 / (2 * deltaBeta β)) * deltaBeta β :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hδ.le
      _ = 1 / 2 := by field_simp [hδ.ne']
  have ht₀_mem : t₀ ∈ Icc c d := ⟨hc_lt.le, hd_gt.le⟩
  let M : ℝ := 2 * (d / c) ^ (3 / 2 : ℝ)
  let K₁ : ℝ := 20 * M ^ 4 * (1 / 2 * c⁻¹ + 4 / 3 * deltaBeta β)
  let K₂ : ℝ := 20 * (1 / 2 * t₀⁻¹ + 4 / 3 * deltaBeta β)
  let K : ℝ := K₁ + K₂
  have hK : 0 ≤ K := by dsimp only [K, K₁, K₂, M]; positivity
  let C_nn : ℝ≥0 := ⟨K, hK⟩
  let f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t x ↦ 5 * V k t β x ^ 4
  let slopeFn : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t x ↦ (t - t₀)⁻¹ * (f t x - f t₀ x)
  let derivFn : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 20 * V k t₀ β x ^ 3 * dV_dt k t₀ β x
  have h_slope_mem : ∀ t ∈ Ioo c d, MemLp (slopeFn t) (ENNReal.ofReal (3 / 2 : ℝ)) volume :=
    fun t ht ↦ ((memLp_five_V_pow_four (hc.trans ht.1) hβ).sub
      (memLp_five_V_pow_four ht₀ hβ)).const_mul _
  have h_pt_deriv (s : ℝ) (hspos : 0 < s) (hsd : s * deltaBeta β < 1)
      (x : EuclideanSpace ℝ (Fin 3)) :
      HasDerivAt (fun r ↦ f r x) (20 * V k s β x ^ 3 * dV_dt k s β x) s := by
    have h1 := ((hasDerivAt_V (k := k) hspos hβ hsd x).fun_pow 4).const_mul 5
    refine h1.congr_deriv ?_
    simp only [Nat.cast_ofNat]; ring
  have h_slope_bound : ∀ t ∈ Ioo c d, ∀ x : EuclideanSpace ℝ (Fin 3),
      |slopeFn t x| ≤ K₁ * V k t₀ β x ^ 4 := fun t ht x ↦ by
    rcases eq_or_ne t t₀ with rfl | hne
    · simp only [slopeFn, sub_self, inv_zero, zero_mul, abs_zero]
      exact mul_nonneg (by dsimp only [K₁, M]; positivity)
        (pow_nonneg (V_nonneg ht₀.le hβ x) 4)
    · have hcont : ContinuousOn (fun s ↦ f s x) (uIcc t₀ t) := fun s hs ↦ by
        have hspos : 0 < s := by
          rcases le_total t₀ t with hle | hle
          · rw [uIcc_of_le hle] at hs; exact ht₀.trans_le hs.1
          · rw [uIcc_of_ge hle] at hs; exact (hc.trans ht.1).trans_le hs.1
        have hsd : s * deltaBeta β < 1 := by
          have hs_le : s ≤ d := by
            rcases le_total t₀ t with hle | hle
            · rw [uIcc_of_le hle] at hs; exact hs.2.trans ht.2.le
            · rw [uIcc_of_ge hle] at hs; exact hs.2.trans hd_gt.le
          exact ((mul_le_mul_of_nonneg_right hs_le hδ.le).trans hdδ).trans_lt (by norm_num)
        exact (h_pt_deriv s hspos hsd x).continuousAt.continuousWithinAt
      have hdiff_s : ∀ s ∈ Ioo (min t₀ t) (max t₀ t),
          HasDerivAt (fun s ↦ f s x) (20 * V k s β x ^ 3 * dV_dt k s β x) s := by
        intro s hs
        have h_min : c ≤ min t₀ t := le_min hc_lt.le ht.1.le
        have hs_mem : s ∈ Icc c d :=
          ⟨h_min.trans hs.1.le, hs.2.le.trans (max_le hd_gt.le ht.2.le)⟩
        have hspos : 0 < s := hc.trans_le hs_mem.1
        have hsd : s * deltaBeta β < 1 :=
          ((mul_le_mul_of_nonneg_right hs_mem.2 hδ.le).trans hdδ).trans_lt (by norm_num)
        exact h_pt_deriv s hspos hsd x
      have hmvt : ∃ s ∈ Ioo (min t₀ t) (max t₀ t),
          20 * V k s β x ^ 3 * dV_dt k s β x = slopeFn t x := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [min_eq_right hlt.le, max_eq_left hlt.le]
          obtain ⟨s, hs, hsq⟩ := exists_hasDerivAt_eq_slope (fun s ↦ f s x) _ hlt
            (by rw [← uIcc_of_ge hlt.le]; exact hcont)
            (fun s hs ↦ hdiff_s s (by rw [min_eq_right hlt.le, max_eq_left hlt.le]; exact hs))
          refine ⟨s, hs, ?_⟩
          dsimp only [slopeFn]
          rw [hsq]; field_simp [sub_ne_zero.mpr hlt.ne]; ring
        · rw [min_eq_left hgt.le, max_eq_right hgt.le]
          obtain ⟨s, hs, hsq⟩ := exists_hasDerivAt_eq_slope (fun s ↦ f s x) _ hgt
            (by rw [← uIcc_of_le hgt.le]; exact hcont)
            (fun s hs ↦ hdiff_s s (by rw [min_eq_left hgt.le, max_eq_right hgt.le]; exact hs))
          refine ⟨s, hs, ?_⟩
          dsimp only [slopeFn]
          rw [hsq]; field_simp [sub_ne_zero.mpr hgt.ne']
      obtain ⟨s, hs, hseq⟩ := hmvt
      have h_min : c ≤ min t₀ t := le_min hc_lt.le ht.1.le
      have hs_mem : s ∈ Icc c d :=
        ⟨h_min.trans hs.1.le, hs.2.le.trans (max_le hd_gt.le ht.2.le)⟩
      have hspos : 0 < s := hc.trans_le hs_mem.1
      have hsδ : s * deltaBeta β ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hs_mem.2 hδ.le).trans hdδ
      have hV_s := V_le_mul_V_of_mem_Icc hc hβ hdδ hs_mem ht₀_mem (k := k) x
      have hV_s_nn := V_nonneg hspos.le hβ (k := k) x
      have hsinv : s⁻¹ ≤ c⁻¹ := inv_anti₀ hc hs_mem.1
      rw [← hseq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20),
        abs_of_nonneg (pow_nonneg hV_s_nn 3)]
      calc 20 * V k s β x ^ 3 * |dV_dt k s β x|
          ≤ 20 * V k s β x ^ 3 * ((1 / 2 * s⁻¹ + 4 / 3 * deltaBeta β) * V k s β x) := by
            gcongr; exact abs_dV_dt_le hspos hβ hsδ x
        _ = 20 * (1 / 2 * s⁻¹ + 4 / 3 * deltaBeta β) * V k s β x ^ 4 := by ring
        _ ≤ 20 * (1 / 2 * c⁻¹ + 4 / 3 * deltaBeta β) * (M * V k t₀ β x) ^ 4 := by gcongr
        _ = K₁ * V k t₀ β x ^ 4 := by dsimp only [K₁, M]; rw [mul_pow]; ring
  have h_eLp := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (m := volume) (l := 𝓝[≠] t₀)
    three_halves_ne_top (f := slopeFn) (g := derivFn)
    (by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨hc_lt, hd_gt⟩)] with t ht
      exact (h_slope_mem t ht).aestronglyMeasurable)
    (memLp_pow_four_three_halves (memLp_V ht₀ hβ (k := k))) (C := C_nn)
    (by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨hc_lt, hd_gt⟩)] with t ht
      refine ae_of_all _ fun x ↦ ?_
      have hV0 := V_nonneg ht₀.le hβ (k := k) x
      have h_deriv_le : |derivFn x| ≤ K₂ * V k t₀ β x ^ 4 := by
        dsimp only [derivFn, K₂]
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20),
          abs_of_nonneg (pow_nonneg hV0 3)]
        calc 20 * V k t₀ β x ^ 3 * |dV_dt k t₀ β x|
            ≤ 20 * V k t₀ β x ^ 3 * ((1 / 2 * t₀⁻¹ + 4 / 3 * deltaBeta β) * V k t₀ β x) := by
              gcongr; exact abs_dV_dt_le ht₀ hβ htδ.le x
          _ = _ := by ring
      have h_sub_le : |slopeFn t x - derivFn x| ≤ K * |V k t₀ β x ^ 4| := by
        rw [abs_of_nonneg (pow_nonneg hV0 4)]
        calc |slopeFn t x - derivFn x|
            ≤ |slopeFn t x| + |derivFn x| := abs_sub _ _
          _ ≤ K₁ * V k t₀ β x ^ 4 + K₂ * V k t₀ β x ^ 4 :=
              add_le_add (h_slope_bound t ht x) h_deriv_le
          _ = K * V k t₀ β x ^ 4 := by dsimp only [K]; ring
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_coe_nnreal (p := C_nn), ← ENNReal.ofReal_mul C_nn.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal h_sub_le)
    (by
      refine ae_of_all _ fun x ↦ ?_
      have hd := h_pt_deriv t₀ ht₀ (htδ.trans (by norm_num)) x
      refine hd.tendsto_slope.congr fun t ↦ ?_
      dsimp only [slopeFn, f]
      rw [slope_def_field, div_eq_inv_mul])
  have hd_main := hasDerivAt_toLp_three_halves (f := f) (g := derivFn)
    (by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ht₀)] with t ht
      exact memLp_five_V_pow_four ht hβ)
    (memLp_twenty_V3_dV ht₀ hβ htδ.le) h_eLp (memLp_five_V_pow_four ht₀ hβ)
  rw [dV4Lp_dt, dite_eq_left_of_eq_true (eq_true ht₀), dite_eq_left_of_eq_true (eq_true hβ),
    dite_eq_left_of_eq_true (eq_true htδ.le)]
  refine hd_main.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht₀] with t ht
  have ht_pos : 0 < t := mem_Ioi.mp ht
  dsimp only [V4Lp]
  rw [dite_eq_left_of_eq_true (eq_true ht_pos), dite_eq_left_of_eq_true (eq_true hβ),
    dite_eq_left_of_eq_true (eq_true (memLp_five_V_pow_four ht_pos hβ))]

private lemma continuousAt_dV4Lp_dt (k : ℕ) {t₀ β : ℝ} (ht₀ : 0 < t₀) (hβ : β < -Real.sqrt 2)
    (htδ : t₀ * deltaBeta β < 1 / 2) :
    let _ := fact_one_le_three_halves
    ContinuousAt (fun t ↦ dV4Lp_dt k t β) t₀ := by
  classical
  let _ := fact_one_le_three_halves
  have hδ := deltaBeta_pos hβ
  let c : ℝ := t₀ / 2
  let d : ℝ := (t₀ + 1 / (2 * deltaBeta β)) / 2
  have hc : 0 < c := by dsimp only [c]; linarith
  have hc_lt : c < t₀ := by dsimp only [c]; linarith
  have h_td_lim : t₀ < 1 / (2 * deltaBeta β) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have hd_gt : t₀ < d := by dsimp only [d]; linarith
  have hdδ : d * deltaBeta β < 1 / 2 := by
    have hd_lt : d < 1 / (2 * deltaBeta β) := by dsimp only [d]; linarith
    calc d * deltaBeta β < (1 / (2 * deltaBeta β)) * deltaBeta β :=
          mul_lt_mul_of_pos_right hd_lt hδ
      _ = 1 / 2 := by field_simp [hδ.ne']
  have ht₀_mem : t₀ ∈ Icc c d := ⟨hc_lt.le, hd_gt.le⟩
  let M : ℝ := 2 * (d / c) ^ (3 / 2 : ℝ)
  let K : ℝ := 20 * M ^ 4 * (1 / 2 * c⁻¹ + 4 / 3 * deltaBeta β) +
    20 * (1 / 2 * t₀⁻¹ + 4 / 3 * deltaBeta β)
  have hK : 0 ≤ K := by dsimp only [K, M]; positivity
  let C_nn : ℝ≥0 := ⟨K, hK⟩
  have h_cont_lp : ContinuousAt
      (fun t ↦ if ht : MemLp (fun x ↦ 20 * V k t β x ^ 3 * dV_dt k t β x)
          (ENNReal.ofReal (3 / 2 : ℝ)) volume then ht.toLp _ else 0) t₀ := by
    refine continuousAt_toLp_three_halves
      (memLp_pow_four_three_halves (memLp_V ht₀ hβ (k := k)))
      (by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hc_lt, hd_gt⟩] with t ht
        have htd : t * deltaBeta β ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_right ht.2.le hδ.le).trans hdδ.le
        exact memLp_twenty_V3_dV (hc.trans ht.1) hβ htd)
      (memLp_twenty_V3_dV ht₀ hβ htδ.le) (C := C_nn)
      (by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hc_lt, hd_gt⟩] with t ht x
        have ht_mem : t ∈ Icc c d := ⟨ht.1.le, ht.2.le⟩
        have htpos := hc.trans ht.1
        have htd : t * deltaBeta β ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_right ht.2.le hδ.le).trans hdδ.le
        have hV_t := V_le_mul_V_of_mem_Icc hc hβ hdδ.le ht_mem ht₀_mem (k := k) x
        have hV_t_nn := V_nonneg htpos.le hβ (k := k) x
        have hV_0_nn := V_nonneg ht₀.le hβ (k := k) x
        have h_tinv : t⁻¹ ≤ c⁻¹ := inv_anti₀ hc ht.1.le
        have h1 : |20 * V k t β x ^ 3 * dV_dt k t β x| ≤
            20 * M ^ 4 * (1 / 2 * c⁻¹ + 4 / 3 * deltaBeta β) * V k t₀ β x ^ 4 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20),
            abs_of_nonneg (pow_nonneg hV_t_nn 3)]
          calc 20 * V k t β x ^ 3 * |dV_dt k t β x|
              ≤ 20 * V k t β x ^ 3 * ((1 / 2 * t⁻¹ + 4 / 3 * deltaBeta β) * V k t β x) := by
                gcongr; exact abs_dV_dt_le htpos hβ htd x
            _ = 20 * (1 / 2 * t⁻¹ + 4 / 3 * deltaBeta β) * V k t β x ^ 4 := by ring
            _ ≤ 20 * (1 / 2 * c⁻¹ + 4 / 3 * deltaBeta β) * (M * V k t₀ β x) ^ 4 := by gcongr
            _ = _ := by dsimp only [M]; rw [mul_pow]; ring
        have h2 : |20 * V k t₀ β x ^ 3 * dV_dt k t₀ β x| ≤
            20 * (1 / 2 * t₀⁻¹ + 4 / 3 * deltaBeta β) * V k t₀ β x ^ 4 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20),
            abs_of_nonneg (pow_nonneg hV_0_nn 3)]
          calc 20 * V k t₀ β x ^ 3 * |dV_dt k t₀ β x|
              ≤ 20 * V k t₀ β x ^ 3 * ((1 / 2 * t₀⁻¹ + 4 / 3 * deltaBeta β) * V k t₀ β x) := by
                gcongr; exact abs_dV_dt_le ht₀ hβ htδ.le x
            _ = _ := by ring
        rw [abs_of_nonneg (pow_nonneg hV_0_nn 4)]
        calc |20 * V k t β x ^ 3 * dV_dt k t β x - 20 * V k t₀ β x ^ 3 * dV_dt k t₀ β x|
            ≤ |20 * V k t β x ^ 3 * dV_dt k t β x| +
                |20 * V k t₀ β x ^ 3 * dV_dt k t₀ β x| := abs_sub _ _
          _ ≤ K * V k t₀ β x ^ 4 := by dsimp only [K, C_nn]; linarith)
      (fun x ↦ by
        have hV : ContinuousAt (fun t ↦ V k t β x) t₀ := by
          simp_rw [V_def]
          exact continuousAt_sum_finset_lo Finset.univ fun j _ ↦
            continuous_pt_Utj_lo hβ j x ht₀ (htδ.trans (by norm_num))
        have hdV : ContinuousAt (fun t ↦ dV_dt k t β x) t₀ := by
          simp_rw [dV_dt_def]
          exact continuousAt_sum_finset_lo Finset.univ fun j _ ↦
            continuous_pt_dUtj_dt_lo hβ j x ht₀ (htδ.trans (by norm_num))
        exact ((continuousAt_const.fun_mul (hV.fun_pow 3)).fun_mul hdV).tendsto)
  refine h_cont_lp.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ⟨hc_lt, hd_gt⟩] with t ht
  have htpos := hc.trans ht.1
  have htd : t * deltaBeta β ≤ 1 / 2 := (mul_le_mul_of_nonneg_right ht.2.le hδ.le).trans hdδ.le
  dsimp only [dV4Lp_dt]
  rw [dite_eq_left_of_eq_true (eq_true htpos), dite_eq_left_of_eq_true (eq_true hβ),
    dite_eq_left_of_eq_true (eq_true htd),
    dite_eq_left_of_eq_true (eq_true (memLp_twenty_V3_dV htpos hβ htd))]

/-- Explicit `t`-derivative `d/dt L₂*(t)` in `DotH1 →L[ℝ] DotH1`. -/
def dL2StarDotH1_dt (k : ℕ) (t β : ℝ) : DotH1 →L[ℝ] DotH1 :=
  let _ := fact_one_le_three_halves; (-rieszInvMulOp (dV4Lp_dt k t β))

private lemma dL2StarDotH1_dt_def (k : ℕ) (t β : ℝ) :
    dL2StarDotH1_dt k t β =
      if ht : 0 < t then
        if hβ : β < -Real.sqrt 2 then
          if htδ : t * deltaBeta β ≤ 1 / 2 then
            let _ := fact_one_le_three_halves
            (-rieszInvMulOp ((memLp_twenty_V3_dV ht hβ htδ).toLp
              (fun x ↦ 20 * V k t β x ^ 3 * dV_dt k t β x)))
          else 0
        else 0
      else 0 := by
  let _ := fact_one_le_three_halves
  dsimp only [dL2StarDotH1_dt, dV4Lp_dt]
  split_ifs <;> simp

/-- Evaluation formula `(dL2StarDotH1_dt k t β) ψ = -rieszInv (20 V³ (dV_dt) embVal ψ)`. -/
theorem dL2StarDotH1_dt_apply {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (htδ : t * deltaBeta β ≤ 1 / 2) (ψ : DotH1)
    (hf : MemLp (fun x ↦ 20 * V k t β x ^ 3 * dV_dt k t β x * embVal ψ x)
        (Sobolev.sobolevDualExp 3) volume := memLp_twenty_V3_dV_embVal ht hβ htδ ψ) :
    let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
      ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
    dL2StarDotH1_dt k t β ψ =
      -rieszInv (hf.toLp (fun x ↦ 20 * V k t β x ^ 3 * dV_dt k t β x * embVal ψ x)) := by
  let _ := fact_one_le_three_halves
  let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
    ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
  rw [dL2StarDotH1_dt_def, dite_eq_left_of_eq_true (eq_true ht),
    dite_eq_left_of_eq_true (eq_true hβ), dite_eq_left_of_eq_true (eq_true htδ),
    neg_apply, rieszInvMulOp_apply_toLp (memLp_twenty_V3_dV ht hβ htδ) ψ hf]

/-- `HasDerivAt` for `t ↦ L2StarDotH1 k t β` in `DotH1 →L[ℝ] DotH1` when
`0 < t₀`, `β < -√2`, and `t₀ δ_β < 1 / 2`. -/
theorem hasDerivAt_L2StarDotH1 (k : ℕ) {t₀ β : ℝ} (ht₀ : 0 < t₀) (hβ : β < -Real.sqrt 2)
    (htδ : t₀ * deltaBeta β < 1 / 2) :
    HasDerivAt (fun t ↦ L2StarDotH1 k t β) (dL2StarDotH1_dt k t₀ β) t₀ := by
  let _ := fact_one_le_three_halves
  have h1 := (rieszInvMulOp.hasFDerivAt.comp_hasDerivAt t₀
    (hasDerivAt_V4Lp (k := k) ht₀ hβ htδ)).const_sub (ContinuousLinearMap.id ℝ DotH1)
  refine h1.congr_deriv ?_
  rfl

/-- `t ↦ L2StarDotH1 k t β` is `C¹` on `Ioo 0 (1 / (2 * δ_β))` in operator norm. -/
theorem contDiffOn_L2StarDotH1 (k : ℕ) {β : ℝ} (hβ : β < -Real.sqrt 2) :
    ContDiffOn ℝ 1 (fun t ↦ L2StarDotH1 k t β) (Ioo 0 (1 / (2 * deltaBeta β))) := by
  classical
  let _ := fact_one_le_three_halves
  let S := Ioo (0 : ℝ) (1 / (2 * deltaBeta β))
  have hS : IsOpen S := isOpen_Ioo
  have hδ := deltaBeta_pos hβ
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen hS]
  have h_diff : DifferentiableOn ℝ (fun t ↦ L2StarDotH1 k t β) S := fun t ht ↦ by
    have htδ : t * deltaBeta β < 1 / 2 := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * deltaBeta β)).mp ht.2; linarith
    exact (hasDerivAt_L2StarDotH1 k ht.1 hβ htδ).differentiableAt.differentiableWithinAt
  refine ⟨h_diff, by simp, contDiffOn_zero.mpr fun t₀ ht₀ ↦ ContinuousAt.continuousWithinAt ?_⟩
  have htδ : t₀ * deltaBeta β < 1 / 2 := by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * deltaBeta β)).mp ht₀.2; linarith
  have h_deriv_eq : ∀ᶠ t in 𝓝 t₀, deriv (fun s ↦ L2StarDotH1 k s β) t = dL2StarDotH1_dt k t β := by
    filter_upwards [hS.mem_nhds ht₀] with t ht
    have htd : t * deltaBeta β < 1 / 2 := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * deltaBeta β)).mp ht.2; linarith
    exact (hasDerivAt_L2StarDotH1 k ht.1 hβ htd).deriv
  refine ContinuousAt.congr_of_eventuallyEq ?_ h_deriv_eq
  exact (continuousAt_neg.comp rieszInvMulOp.continuous.continuousAt).comp
    (continuousAt_dV4Lp_dt k ht₀.1 hβ htδ)

/-! ### 4. Hilbert Invertibility Criterion for Symmetric Bounded-Below Operators -/

/-- Any bounded symmetric operator `T : H →L[ℝ] H` on a real Hilbert space satisfying
`∀ x, ‖x‖ ≤ C * ‖T x‖` (`C > 0`) is a continuous linear equivalence `H ≃L[ℝ] H`. -/
def continuousLinearEquiv_of_isSymmetric_of_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →L[ℝ] H) (hT : (T : H →ₗ[ℝ] H).IsSymmetric) {C : ℝ} (_hC : 0 < C)
    (hbd : ∀ x : H, ‖x‖ ≤ C * ‖T x‖) : H ≃L[ℝ] H :=
  have hinj : T.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    change (T : H →ₗ[ℝ] H) x = 0 at hx
    have h0 : ‖x‖ ≤ 0 := by
      calc ‖x‖ ≤ C * ‖T x‖ := hbd x
        _ = C * ‖(0 : H)‖ := by rw [show T x = (T : H →ₗ[ℝ] H) x from rfl, hx]
        _ = 0 := by simp
    exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg x))
  have hanti : AntilipschitzWith C.toNNReal T :=
    T.antilipschitz_of_bound fun x ↦ by
      calc ‖x‖ ≤ C * ‖T x‖ := hbd x
        _ ≤ (C.toNNReal : ℝ) * ‖T x‖ :=
          mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _)
  have hclosed : IsClosed (T.range : Set H) := by
    have hrange : (T.range : Set H) = Set.range ⇑T :=
      Set.ext fun y ↦ by simp only [SetLike.mem_coe, LinearMap.mem_range, Set.mem_range]; rfl
    rw [hrange]
    exact hanti.isClosed_range T.uniformContinuous
  have horth : T.rangeᗮ = ⊥ := by
    rw [T.orthogonal_range, hT.clm_adjoint_eq]
    exact hinj
  have hsurj : T.range = ⊤ := by
    have hclo : T.range.topologicalClosure = ⊤ :=
      Submodule.topologicalClosure_eq_top_iff.mpr horth
    rwa [hclosed.submodule_topologicalClosure_eq] at hclo
  ContinuousLinearEquiv.ofBijective T hinj hsurj

/-- Coercion of `continuousLinearEquiv_of_isSymmetric_of_bound` agrees with `T`. -/
@[simp]
theorem coeFn_continuousLinearEquiv_of_isSymmetric_of_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →L[ℝ] H) (hT : (T : H →ₗ[ℝ] H).IsSymmetric) {C : ℝ} (hC : 0 < C)
    (hbd : ∀ x : H, ‖x‖ ≤ C * ‖T x‖) :
    ⇑(continuousLinearEquiv_of_isSymmetric_of_bound T hT hC hbd) = T := by rfl

/-- Pointwise inverse norm bound `‖e.symm y‖ ≤ C * ‖y‖` for
`continuousLinearEquiv_of_isSymmetric_of_bound`. -/
theorem norm_symm_apply_le_of_isSymmetric_of_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →L[ℝ] H) (hT : (T : H →ₗ[ℝ] H).IsSymmetric) {C : ℝ} (hC : 0 < C)
    (hbd : ∀ x : H, ‖x‖ ≤ C * ‖T x‖) (y : H) :
    ‖(continuousLinearEquiv_of_isSymmetric_of_bound T hT hC hbd).symm y‖ ≤ C * ‖y‖ := by
  let e := continuousLinearEquiv_of_isSymmetric_of_bound T hT hC hbd
  calc ‖e.symm y‖ ≤ C * ‖T (e.symm y)‖ := hbd (e.symm y)
    _ = C * ‖e (e.symm y)‖ := by
        rw [coeFn_continuousLinearEquiv_of_isSymmetric_of_bound]
    _ = C * ‖y‖ := by rw [e.apply_symm_apply]

/-- Operator-norm inverse bound `‖e.symm‖ ≤ C` for
`continuousLinearEquiv_of_isSymmetric_of_bound`. -/
theorem opNorm_symm_le_of_isSymmetric_of_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →L[ℝ] H) (hT : (T : H →ₗ[ℝ] H).IsSymmetric) {C : ℝ} (hC : 0 < C)
    (hbd : ∀ x : H, ‖x‖ ≤ C * ‖T x‖) :
    ‖((continuousLinearEquiv_of_isSymmetric_of_bound T hT hC hbd).symm : H →L[ℝ] H)‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC.le
    (norm_symm_apply_le_of_isSymmetric_of_bound T hT hC hbd)

end Papers.arxiv_2411_07951
