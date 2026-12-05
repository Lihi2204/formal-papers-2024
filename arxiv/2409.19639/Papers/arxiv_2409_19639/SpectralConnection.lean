module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Lis, "Zeros of Planar Ising Models
   via Flat SU(2) Connections", arXiv:2409.19639, https://arxiv.org/abs/2409.19639, DOI:
   https://doi.org/10.1007/s00220-025-05516-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SurfaceEmbedding.GraphConnection
public import PaperLib.Geometry.Euclidean.SpinorRotation
public import Papers.arxiv_2409_19639.SpectralRigidity

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The `SU(2)` Edge Connection and Covariant Spinor Equivalence

This module completes the formalization of Section 2.3 of `arXiv:2409.19639`
(*Zeros of Planar Ising Models via Flat SU(2) Connections* by Marcin Lis) under standard Lean
axioms:

1. **Arm propagation**: `prod_armStepFactor` and `arm_propagation_of_mem_ker`, establishing the
   exact phase `exp(i/2 * (ϑ_e + α_e))` accumulated along the subdivided dual edge `armDart e`.
2. **The `SU(2)` edge transition connection**: `upsilonEdge` defined directly in `ZXZ` Euler
   factorization `upsilonZ (β_e - π/2) * upsilonX ϑ_e * upsilonZ (π/2 - α_e - β_e)`, its four
   explicit matrix entries (`upsilonEdge_apply_zero_zero`, `_zero_one`, `_one_zero`, `_one_one`),
   and `isGraphConnection_upsilonEdge` (`IsGraphConnection Φ.dualGraph (upsilonEdge decomp)`).
3. **Covariant spinor equivalence**: `IsCovariantSpinorSection`, `covariantSpinorSections`,
   `kerOneSubLambdaEquivCovariantSections : LinearMap.ker (1 - Λ).mulVecLin ≃ₗ[ℂ] ...`, and
   `kerOneSubLambdaEquivSpinorOfFlat` identifying `ker(1 - Λ) ≃ₗ[ℂ] (Fin 2 → ℂ)` whenever the
   `SU(2)` connection is flat on a connected dual graph.

## Source correspondence

* `3d.tex`, lines 402–455: arm phase propagation, explicit
  `SU(2)` connection `Υ_{uu'}`, Euler-angle decomposition, and covariant spinor equivalence for
  `\ker(1 - \Lambda)`.
-/

public section

universe u w

namespace Papers.arxiv_2409_19639

open Matrix Real SimpleGraph

/-! ### 1. Arm phase propagation along subdivided dual edges -/

section ArmPropagation

variable {V : Type u} {G : SimpleGraph V} {Φ : G.SurfaceEmbedding.{u, w}}
  {htri : Φ.IsTriangulation} {ho : Φ.IsConsistentOrientation} {hsd : Φ.IsSimpleDual}
  {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ} {k : ℕ}

private theorem armVertex_eq_inr_left (e : Φ.dualGraph.Dart) {i : Fin (2 * k + 4)}
    (h0 : i.1 ≠ 0) (hk : i.1 ≤ k + 1) :
    SubdividedPlanarDecomposition.armVertex (k := k) e i =
      Sum.inr (e, ⟨i.1 - 1, by omega⟩) := by
  rw [SubdividedPlanarDecomposition.armVertex_def, dite_eq_right h0, dite_eq_left hk]

private theorem armVertex_eq_inr_right (e : Φ.dualGraph.Dart) {i : Fin (2 * k + 4)}
    (hk : ¬ i.1 ≤ k + 1) (hlast : i.1 ≤ 2 * k + 2) :
    SubdividedPlanarDecomposition.armVertex (k := k) e i =
      Sum.inr (e.symm, ⟨2 * k + 2 - i.1, by omega⟩) := by
  rw [SubdividedPlanarDecomposition.armVertex_def, dite_eq_right (by omega), dite_eq_right hk,
    dite_eq_left hlast]

private theorem armVertex_eq_inl_right (e : Φ.dualGraph.Dart) {i : Fin (2 * k + 4)}
    (hlast : ¬ i.1 ≤ 2 * k + 2) :
    SubdividedPlanarDecomposition.armVertex (k := k) e i = Sum.inl e.snd := by
  rw [SubdividedPlanarDecomposition.armVertex_def, dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right hlast]

private theorem dualSubGraphDirWeight_armDart_of_pos (e : Φ.dualGraph.Dart)
    {r : Fin (2 * k + 3)} (hr : 0 < r.1) :
    dualSubGraphDirWeight Φ htri ho hsd x n k
        (SubdividedPlanarDecomposition.armDart (k := k) e r) =
      if r.1 = k + 1 then
        Complex.exp (Complex.I *
          (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e : ℂ) / 4)
      else 1 := by
  have hlt := r.isLt
  have hmk : ∀ (a b : Φ.Face ⊕ (Φ.dualGraph.Dart × Fin (k + 1)))
      (ha : SubdividedPlanarDecomposition.armVertex (k := k) e r.castSucc = a)
      (hb : SubdividedPlanarDecomposition.armVertex (k := k) e r.succ = b),
      ∃ h : (dualSubGraph Φ k).Adj a b,
        SubdividedPlanarDecomposition.armDart (k := k) e r = ⟨(a, b), h⟩ := by
    intro a b ha hb
    refine ⟨?_, Dart.ext _ _ (Prod.ext ?_ ?_)⟩
    · rw [← ha, ← hb]; exact SubdividedPlanarDecomposition.armVertex_adj e r
    · rw [SubdividedPlanarDecomposition.armDart_def]; exact ha
    · rw [SubdividedPlanarDecomposition.armDart_def]; exact hb
  by_cases h1 : r.1 ≤ k
  · have hsucc_eq : SubdividedPlanarDecomposition.armVertex (k := k) e r.succ =
        Sum.inr (e, ⟨r.1, by omega⟩) := by
      rw [armVertex_eq_inr_left e (by simp) (by simp; omega)]
      exact congrArg (fun j ↦ Sum.inr (e, j)) (Fin.ext (by simp))
    obtain ⟨hadj, hdart⟩ := hmk (Sum.inr (e, ⟨r.1 - 1, by omega⟩)) (Sum.inr (e, ⟨r.1, by omega⟩))
      (armVertex_eq_inr_left e (by rw [Fin.val_castSucc]; omega) (by rw [Fin.val_castSucc]; omega))
      hsucc_eq
    rw [hdart, dualSubGraphDirWeight_inr_inr]
    simp only [↓reduceIte, show ¬ r.1 = k + 1 by omega]
  · by_cases hk : r.1 = k + 1
    · obtain ⟨hadj, hdart⟩ := hmk (Sum.inr (e, ⟨k, by omega⟩)) (Sum.inr (e.symm, ⟨k, by omega⟩))
        (by rw [armVertex_eq_inr_left e (by rw [Fin.val_castSucc]; omega)
              (by rw [Fin.val_castSucc]; omega)]
            exact congrArg (fun j ↦ Sum.inr (e, j)) (Fin.ext (by simp [hk])))
        (by rw [armVertex_eq_inr_right e (by simp [hk]) (by simp [hk]; omega)]
            exact congrArg (fun j ↦ Sum.inr (e.symm, j)) (Fin.ext (by simp [hk]; omega)))
      rw [hdart, dualSubGraphDirWeight_inr_inr]
      split_ifs with he
      · exact (e.symm_ne he.symm).elim
      · rfl
    · by_cases h2 : r.1 ≤ 2 * k + 1
      · obtain ⟨hadj, hdart⟩ := hmk (Sum.inr (e.symm, ⟨2 * k + 2 - r.1, by omega⟩))
            (Sum.inr (e.symm, ⟨2 * k + 2 - (r.1 + 1), by omega⟩))
          (armVertex_eq_inr_right e (by rw [Fin.val_castSucc]; omega)
            (by rw [Fin.val_castSucc]; omega))
          (armVertex_eq_inr_right e (by simp; omega) (by simp; omega))
        rw [hdart, dualSubGraphDirWeight_inr_inr]
        split_ifs with he
        · rfl
        · exact (he rfl).elim
      · obtain ⟨hadj, hdart⟩ := hmk (Sum.inr (e.symm, ⟨0, by omega⟩)) (Sum.inl e.snd)
          (by rw [armVertex_eq_inr_right e (by rw [Fin.val_castSucc]; omega)
                (by rw [Fin.val_castSucc]; omega)]
              exact congrArg (fun j ↦ Sum.inr (e.symm, j)) (Fin.ext (by simp; omega)))
          (armVertex_eq_inl_right e (by simp; omega))
        rw [hdart, dualSubGraphDirWeight_inr_inl]
        simp [hk]

/-- Total arm step product along the `2k + 2` interior steps of dual dart `e`:
`∏ j, armStepFactor decomp e j = exp(i/2 * (ϑ_e + α_e))`. -/
theorem prod_armStepFactor
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (e : Φ.dualGraph.Dart) :
    ∏ j : Fin (2 * k + 2), armStepFactor decomp e j =
      Complex.exp (Complex.I / 2 *
        ((dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e +
          decomp.alphaAngle e : ℝ) : ℂ)) := by
  simp_rw [armStepFactor_def, Finset.prod_mul_distrib]
  have h1 : ∏ j : Fin (2 * k + 2),
      dualSubGraphDirWeight Φ htri ho hsd x n k
        (SubdividedPlanarDecomposition.armDart (k := k) e j.castSucc).symm =
      Complex.exp (Complex.I *
        (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e : ℂ) / 4) := by
    have hterm : ∀ j : Fin (2 * k + 2),
        dualSubGraphDirWeight Φ htri ho hsd x n k
          (SubdividedPlanarDecomposition.armDart (k := k) e j.castSucc).symm =
        if j = ⟨k + 1, by omega⟩ then
          Complex.exp (Complex.I *
            (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e : ℂ) / 4)
        else 1 := by
      intro j
      have hj := j.isLt
      have hsym : (SubdividedPlanarDecomposition.armDart (k := k) e j.castSucc).symm =
          SubdividedPlanarDecomposition.armDart (k := k) e.symm j.castSucc.rev := by
        rw [SubdividedPlanarDecomposition.armDart_symm, Fin.rev_rev]
      rw [hsym, dualSubGraphDirWeight_armDart_of_pos e.symm
        (by rw [Fin.val_rev, Fin.val_castSucc]; omega), dihedralAngle_symm]
      have hiff : j.castSucc.rev.1 = k + 1 ↔ j = ⟨k + 1, by omega⟩ := by
        rw [Fin.val_rev, Fin.val_castSucc, Fin.ext_iff]; dsimp only; omega
      simp only [hiff]
    simp_rw [hterm]
    rw [Finset.prod_eq_single (⟨k + 1, by omega⟩ : Fin (2 * k + 2))]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h2 : ∏ j : Fin (2 * k + 2),
      dualSubGraphDirWeight Φ htri ho hsd x n k
        (SubdividedPlanarDecomposition.armDart (k := k) e j.succ) =
      Complex.exp (Complex.I *
        (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e : ℂ) / 4) := by
    have hterm : ∀ j : Fin (2 * k + 2),
        dualSubGraphDirWeight Φ htri ho hsd x n k
          (SubdividedPlanarDecomposition.armDart (k := k) e j.succ) =
        if j = ⟨k, by omega⟩ then
          Complex.exp (Complex.I *
            (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e : ℂ) / 4)
        else 1 := by
      intro j
      rw [dualSubGraphDirWeight_armDart_of_pos e (by simp)]
      have hiff : j.succ.1 = k + 1 ↔ j = ⟨k, by omega⟩ := by
        rw [Fin.val_succ, Fin.ext_iff]; dsimp only; omega
      simp only [hiff]
    simp_rw [hterm]
    rw [Finset.prod_eq_single (⟨k, by omega⟩ : Fin (2 * k + 2))]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h3 : ∏ j : Fin (2 * k + 2),
      Complex.exp (Complex.I / 2 *
        (turningAngle decomp.vertexPos
          (SubdividedPlanarDecomposition.armDart (k := k) e j.castSucc)
          (SubdividedPlanarDecomposition.armDart (k := k) e j.succ) : ℂ)) =
      Complex.exp (Complex.I / 2 * (decomp.alphaAngle e : ℂ)) := by
    rw [← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum, ← decomp.alphaAngle_def]
  rw [h1, h2, h3, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

private noncomputable def armPrefixProd
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (e : Φ.dualGraph.Dart) (j : Fin (2 * k + 3)) : ℂ :=
  ∏ r ∈ Finset.univ.filter (fun r : Fin (2 * k + 2) ↦ r.1 < j.1), armStepFactor decomp e r

private theorem armPrefixProd_zero
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (e : Φ.dualGraph.Dart) : armPrefixProd decomp e 0 = 1 := by
  simp [armPrefixProd]

private theorem armPrefixProd_succ
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (e : Φ.dualGraph.Dart) (j : Fin (2 * k + 2)) :
    armPrefixProd decomp e j.succ =
      armPrefixProd decomp e j.castSucc * armStepFactor decomp e j := by
  dsimp only [armPrefixProd]
  have hset : Finset.univ.filter (fun r : Fin (2 * k + 2) ↦ r.1 < j.succ.1) =
      insert j (Finset.univ.filter (fun r : Fin (2 * k + 2) ↦ r.1 < j.castSucc.1)) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff, Nat.le_iff_lt_or_eq, Fin.ext_iff, or_comm]
  have hnotmem : j ∉ Finset.univ.filter (fun r : Fin (2 * k + 2) ↦ r.1 < j.castSucc.1) := by
    simp
  rw [hset, Finset.prod_insert hnotmem, mul_comm]

private theorem armPrefixProd_last
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (e : Φ.dualGraph.Dart) :
    armPrefixProd decomp e (Fin.last (2 * k + 2)) =
      Complex.exp (Complex.I / 2 *
        ((dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e +
          decomp.alphaAngle e : ℝ) : ℂ)) := by
  have hset : Finset.univ.filter (fun r : Fin (2 * k + 2) ↦ r.1 < (Fin.last (2 * k + 2)).1) =
      Finset.univ := by
    ext r; simp
  rw [armPrefixProd, hset, prod_armStepFactor]

private theorem armPrefixProd_ne_zero
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (e : Φ.dualGraph.Dart) (j : Fin (2 * k + 3)) : armPrefixProd decomp e j ≠ 0 := by
  rw [armPrefixProd, Finset.prod_ne_zero_iff]
  intro r _
  exact norm_ne_zero_iff.mp (by rw [norm_armStepFactor]; exact one_ne_zero)

private theorem armStepFactor_ne_zero
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (e : Φ.dualGraph.Dart) (j : Fin (2 * k + 2)) : armStepFactor decomp e j ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_armStepFactor]; exact one_ne_zero)

private theorem arm_prefix_eq_of_mem_ker
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    {φ : (dualSubGraph Φ k).Dart → ℂ} (hker : (1 - subdividedLambda decomp) *ᵥ φ = 0)
    (e : Φ.dualGraph.Dart) (j : Fin (2 * k + 3)) :
    φ (SubdividedPlanarDecomposition.armDart (k := k) e 0) =
      armPrefixProd decomp e j * φ (SubdividedPlanarDecomposition.armDart (k := k) e j) := by
  have hfix : subdividedLambda decomp *ᵥ φ = φ := by
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at hker; exact hker.symm
  refine Fin.induction ?_ ?_ j
  · rw [armPrefixProd_zero, one_mul]
  · intro i ih
    have hstep := congrFun hfix (SubdividedPlanarDecomposition.armDart (k := k) e i.castSucc)
    rw [subdividedLambda_mulVec_armDart_castSucc] at hstep
    rw [ih, ← hstep, armPrefixProd_succ, mul_assoc]

/-- **Arm propagation along subdivided dual edges**: for every `φ ∈ ker(1 - Λ)` and dual dart `e`,
`φ(s_e) = exp(i/2 * (ϑ_e + α_e)) * φ(s_{e.symm}.symm)`. -/
theorem arm_propagation_of_mem_ker
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    {φ : (dualSubGraph Φ k).Dart → ℂ} (hker : (1 - subdividedLambda decomp) *ᵥ φ = 0)
    (e : Φ.dualGraph.Dart) :
    φ (faceSpokeDart Φ k e) =
      Complex.exp (Complex.I / 2 *
        ((dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e +
          decomp.alphaAngle e : ℝ) : ℂ)) *
        φ (faceSpokeDart Φ k e.symm).symm := by
  have h := arm_prefix_eq_of_mem_ker decomp hker e (Fin.last (2 * k + 2))
  rw [armPrefixProd_last, ← faceSpokeDart_def,
    show SubdividedPlanarDecomposition.armDart (k := k) e (Fin.last (2 * k + 2)) =
      (faceSpokeDart Φ k e.symm).symm by
      rw [faceSpokeDart_symm_eq_armDart_last, Dart.symm_symm]] at h
  exact h

end ArmPropagation

/-! ### 2. The `SU(2)` edge transition connection `upsilonEdge` -/

section SU2Connection

variable {V : Type u} {G : SimpleGraph V} {Φ : G.SurfaceEmbedding.{u, w}}
  {htri : Φ.IsTriangulation} {ho : Φ.IsConsistentOrientation} {hsd : Φ.IsSimpleDual}
  {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ} {k : ℕ}

/-- The `SU(2)` edge transition matrix `Υ_e` along dual dart `e` in `ZXZ` Euler form:
`upsilonZ (β_e - π/2) * upsilonX ϑ_e * upsilonZ (π/2 - α_e - β_e)`. -/
noncomputable def upsilonEdge
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (e : Φ.dualGraph.Dart) : TauCeti.SU2 :=
  EuclideanGeometry.upsilonZ (decomp.toFaceIsometry.betaAngle hsd e - π / 2) *
  EuclideanGeometry.upsilonX
    (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e) *
  EuclideanGeometry.upsilonZ
    (π / 2 - decomp.alphaAngle e - decomp.toFaceIsometry.betaAngle hsd e)

/-- Definitional unfolding of `upsilonEdge` into its `ZXZ` Euler-angle factorization. -/
theorem upsilonEdge_def
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (e : Φ.dualGraph.Dart) :
    upsilonEdge decomp e =
      EuclideanGeometry.upsilonZ (decomp.toFaceIsometry.betaAngle hsd e - π / 2) *
      EuclideanGeometry.upsilonX
        (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e) *
      EuclideanGeometry.upsilonZ
        (π / 2 - decomp.alphaAngle e - decomp.toFaceIsometry.betaAngle hsd e) := by rfl

private theorem exp_I_pi_div_two :
    Complex.exp (Complex.I * ((π / 2 : ℝ) : ℂ)) = Complex.I := by
  rw [show Complex.I * ((π / 2 : ℝ) : ℂ) = (π : ℂ) / 2 * Complex.I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]

private theorem exp_neg_I_pi_div_two :
    Complex.exp (-Complex.I * ((π / 2 : ℝ) : ℂ)) = -Complex.I := by
  rw [show -Complex.I * ((π / 2 : ℝ) : ℂ) = -(Complex.I * ((π / 2 : ℝ) : ℂ)) by ring,
    Complex.exp_neg, exp_I_pi_div_two, Complex.inv_I]

private theorem coe_upsilonZ_mul_upsilonX_mul_upsilonZ (ψ ϑ φ : ℝ) :
    ((EuclideanGeometry.upsilonZ ψ * EuclideanGeometry.upsilonX ϑ *
        EuclideanGeometry.upsilonZ φ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of
        ![![Complex.exp (Complex.I * ((ψ + φ : ℝ) : ℂ) / 2) * (Real.cos (ϑ / 2) : ℂ),
            Complex.exp (Complex.I * ((ψ - φ : ℝ) : ℂ) / 2) * (Real.sin (ϑ / 2) : ℂ)],
          ![-Complex.exp (-Complex.I * ((ψ - φ : ℝ) : ℂ) / 2) * (Real.sin (ϑ / 2) : ℂ),
            Complex.exp (-Complex.I * ((ψ + φ : ℝ) : ℂ) / 2) * (Real.cos (ϑ / 2) : ℂ)]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      EuclideanGeometry.upsilonZ_apply_zero_zero, EuclideanGeometry.upsilonZ_apply_zero_one,
      EuclideanGeometry.upsilonZ_apply_one_zero, EuclideanGeometry.upsilonZ_apply_one_one,
      EuclideanGeometry.upsilonX_apply_zero_zero, EuclideanGeometry.upsilonX_apply_zero_one,
      EuclideanGeometry.upsilonX_apply_one_zero, EuclideanGeometry.upsilonX_apply_one_one,
      mul_zero, zero_mul, add_zero, zero_add]
  · rw [mul_right_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  · rw [mul_right_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  · rw [mul_neg, neg_mul, mul_right_comm, ← Complex.exp_add, ← neg_mul]
    rw [show -Complex.I * (ψ : ℂ) / 2 + Complex.I * (φ : ℂ) / 2 =
      -Complex.I * ((ψ - φ : ℝ) : ℂ) / 2 by push_cast; ring]
  · rw [mul_right_comm, ← Complex.exp_add]; congr 2; push_cast; ring

/-- Explicit `(0, 0)` matrix entry of `upsilonEdge decomp e`:
`exp(-i α_e / 2) * cos(ϑ_e / 2)`. -/
@[simp, grind =]
theorem upsilonEdge_apply_zero_zero
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (e : Φ.dualGraph.Dart) :
    (upsilonEdge decomp e : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      Complex.exp (-Complex.I / 2 * (decomp.alphaAngle e : ℂ)) *
        (Real.cos
          (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e / 2) : ℂ) := by
  rw [upsilonEdge_def, coe_upsilonZ_mul_upsilonX_mul_upsilonZ]
  change Complex.exp _ * _ = _
  congr 2; push_cast; ring

/-- Explicit `(0, 1)` matrix entry of `upsilonEdge decomp e`:
`-i * exp(i α_e / 2 + i β_e) * sin(ϑ_e / 2)`. -/
@[simp, grind =]
theorem upsilonEdge_apply_zero_one
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (e : Φ.dualGraph.Dart) :
    (upsilonEdge decomp e : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
      -Complex.I *
        Complex.exp (Complex.I / 2 * (decomp.alphaAngle e : ℂ) +
          Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ)) *
        (Real.sin
          (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e / 2) : ℂ) := by
  rw [upsilonEdge_def, coe_upsilonZ_mul_upsilonX_mul_upsilonZ]
  change Complex.exp _ * _ = _
  have hexp :
      Complex.I * (((decomp.toFaceIsometry.betaAngle hsd e - π / 2) -
          (π / 2 - decomp.alphaAngle e - decomp.toFaceIsometry.betaAngle hsd e) : ℝ) : ℂ) / 2 =
      -Complex.I * ((π / 2 : ℝ) : ℂ) +
        (Complex.I / 2 * (decomp.alphaAngle e : ℂ) +
          Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ)) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, exp_neg_I_pi_div_two]

/-- Explicit `(1, 0)` matrix entry of `upsilonEdge decomp e`:
`-i * exp(-i α_e / 2 - i β_e) * sin(ϑ_e / 2)`. -/
@[simp, grind =]
theorem upsilonEdge_apply_one_zero
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (e : Φ.dualGraph.Dart) :
    (upsilonEdge decomp e : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
      -Complex.I *
        Complex.exp (-Complex.I / 2 * (decomp.alphaAngle e : ℂ) -
          Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ)) *
        (Real.sin
          (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e / 2) : ℂ) := by
  rw [upsilonEdge_def, coe_upsilonZ_mul_upsilonX_mul_upsilonZ]
  change -Complex.exp _ * _ = _
  have hexp :
      -Complex.I * (((decomp.toFaceIsometry.betaAngle hsd e - π / 2) -
          (π / 2 - decomp.alphaAngle e - decomp.toFaceIsometry.betaAngle hsd e) : ℝ) : ℂ) / 2 =
      Complex.I * ((π / 2 : ℝ) : ℂ) +
        (-Complex.I / 2 * (decomp.alphaAngle e : ℂ) -
          Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ)) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, exp_I_pi_div_two]; ring

/-- Explicit `(1, 1)` matrix entry of `upsilonEdge decomp e`:
`exp(i α_e / 2) * cos(ϑ_e / 2)`. -/
@[simp, grind =]
theorem upsilonEdge_apply_one_one
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (e : Φ.dualGraph.Dart) :
    (upsilonEdge decomp e : Matrix (Fin 2) (Fin 2) ℂ) 1 1 =
      Complex.exp (Complex.I / 2 * (decomp.alphaAngle e : ℂ)) *
        (Real.cos
          (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e / 2) : ℂ) := by
  rw [upsilonEdge_def, coe_upsilonZ_mul_upsilonX_mul_upsilonZ]
  change Complex.exp _ * _ = _
  congr 2; push_cast; ring

private theorem exp_I_mul_betaAngle_symm
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (hori : IsOrientedImmersion Φ htri ho x n) (e : Φ.dualGraph.Dart) :
    Complex.exp (Complex.I * (decomp.toFaceIsometry.betaAngle hsd e.symm : ℂ)) =
      -Complex.exp (Complex.I * (decomp.alphaAngle e : ℂ) +
        Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ)) := by
  have h := decomp.exp_I_mul_betaAngle_sub_symm hori e
  have hmul := congrArg (· *
    (Complex.exp (Complex.I * (decomp.toFaceIsometry.betaAngle hsd e.symm : ℂ)) *
      Complex.exp (Complex.I * (decomp.alphaAngle e : ℂ)))) h
  have hlhs :
      Complex.exp (Complex.I *
          ((decomp.toFaceIsometry.betaAngle hsd e -
            decomp.toFaceIsometry.betaAngle hsd e.symm : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * (decomp.toFaceIsometry.betaAngle hsd e.symm : ℂ)) *
          Complex.exp (Complex.I * (decomp.alphaAngle e : ℂ))) =
      Complex.exp (Complex.I * (decomp.alphaAngle e : ℂ) +
        Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have hrhs :
      -Complex.exp (-Complex.I * (decomp.alphaAngle e : ℂ)) *
        (Complex.exp (Complex.I * (decomp.toFaceIsometry.betaAngle hsd e.symm : ℂ)) *
          Complex.exp (Complex.I * (decomp.alphaAngle e : ℂ))) =
      -Complex.exp (Complex.I * (decomp.toFaceIsometry.betaAngle hsd e.symm : ℂ)) := by
    rw [neg_mul, ← mul_assoc, mul_right_comm, ← Complex.exp_add]
    have h0 :
        -Complex.I * (decomp.alphaAngle e : ℂ) + Complex.I * (decomp.alphaAngle e : ℂ) = 0 := by
      ring
    rw [h0, Complex.exp_zero, one_mul]
  rw [hlhs, hrhs] at hmul
  exact (neg_eq_iff_eq_neg.mp hmul.symm)

private theorem exp_neg_I_mul_betaAngle_symm
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (hori : IsOrientedImmersion Φ htri ho x n) (e : Φ.dualGraph.Dart) :
    Complex.exp (-Complex.I * (decomp.toFaceIsometry.betaAngle hsd e.symm : ℂ)) =
      -Complex.exp (-Complex.I * (decomp.alphaAngle e : ℂ) -
        Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ)) := by
  have h := congrArg (·⁻¹) (exp_I_mul_betaAngle_symm decomp hori e)
  rw [← Complex.exp_neg, inv_neg, ← Complex.exp_neg] at h
  have h1 : -(Complex.I * (decomp.toFaceIsometry.betaAngle hsd e.symm : ℂ)) =
      -Complex.I * (decomp.toFaceIsometry.betaAngle hsd e.symm : ℂ) := by ring
  have h2 : -(Complex.I * (decomp.alphaAngle e : ℂ) +
      Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ)) =
      -Complex.I * (decomp.alphaAngle e : ℂ) -
        Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ) := by ring
  rwa [h1, h2] at h

/-- **Graph connection property**: `upsilonEdge decomp` is an `SU(2)`-connection on `Φ.dualGraph`,
i.e., `upsilonEdge decomp e.symm = (upsilonEdge decomp e)⁻¹` for every dual dart `e`. -/
theorem isGraphConnection_upsilonEdge
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (hori : IsOrientedImmersion Φ htri ho x n) :
    SimpleGraph.IsGraphConnection Φ.dualGraph (upsilonEdge decomp) := by
  rw [SimpleGraph.isGraphConnection_iff]
  intro e
  apply eq_inv_of_mul_eq_one_right
  apply Subtype.ext
  have hα : decomp.alphaAngle e.symm = -decomp.alphaAngle e := decomp.alphaAngle_symm e
  have hϑ : dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e.symm =
      dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e :=
    dihedralAngle_symm _ _ _ _ _ _ e
  have hβp := exp_I_mul_betaAngle_symm decomp hori e
  have hβm := exp_neg_I_mul_betaAngle_symm decomp hori e
  have h01s :
      (upsilonEdge decomp e.symm : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
        Complex.I *
          Complex.exp (Complex.I / 2 * (decomp.alphaAngle e : ℂ) +
            Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ)) *
          (Real.sin
            (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e / 2) : ℂ) := by
    rw [upsilonEdge_apply_zero_one, hα, hϑ, Complex.exp_add, hβp]
    have hcombine :
        Complex.exp (Complex.I / 2 * ((-decomp.alphaAngle e : ℝ) : ℂ)) *
          -Complex.exp (Complex.I * (decomp.alphaAngle e : ℂ) +
            Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ)) =
        -Complex.exp (Complex.I / 2 * (decomp.alphaAngle e : ℂ) +
          Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ)) := by
      rw [mul_neg, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hcombine]; ring
  have h10s :
      (upsilonEdge decomp e.symm : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
        Complex.I *
          Complex.exp (-Complex.I / 2 * (decomp.alphaAngle e : ℂ) -
            Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ)) *
          (Real.sin
            (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e / 2) : ℂ) := by
    rw [upsilonEdge_apply_one_zero, hα, hϑ, sub_eq_add_neg, Complex.exp_add,
      show -(Complex.I * (decomp.toFaceIsometry.betaAngle hsd e.symm : ℂ)) =
        -Complex.I * (decomp.toFaceIsometry.betaAngle hsd e.symm : ℂ) by ring, hβm]
    have hcombine :
        Complex.exp (-Complex.I / 2 * ((-decomp.alphaAngle e : ℝ) : ℂ)) *
          -Complex.exp (-Complex.I * (decomp.alphaAngle e : ℂ) -
            Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ)) =
        -Complex.exp (-Complex.I / 2 * (decomp.alphaAngle e : ℂ) -
          Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ)) := by
      rw [mul_neg, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hcombine]; ring
  have hcs :
      ((Real.cos (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e / 2) : ℂ) ^ 2 +
        (Real.sin (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e / 2) : ℂ) ^ 2) =
      1 := by
    norm_cast; exact Real.cos_sq_add_sin_sq _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Submonoid.coe_mul, Submonoid.coe_one, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_two, Fin.isValue, ite_true, ite_false, Fin.zero_eta, Fin.mk_one,
      zero_ne_one, one_ne_zero, upsilonEdge_apply_zero_zero, upsilonEdge_apply_zero_one,
      upsilonEdge_apply_one_zero, upsilonEdge_apply_one_one, h01s, h10s, hα, hϑ]
  · have he1 : Complex.exp (-Complex.I / 2 * (decomp.alphaAngle e : ℂ)) *
        Complex.exp (-Complex.I / 2 * ((-decomp.alphaAngle e : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, show -Complex.I / 2 * (decomp.alphaAngle e : ℂ) +
        -Complex.I / 2 * ((-decomp.alphaAngle e : ℝ) : ℂ) = 0 by push_cast; ring, Complex.exp_zero]
    have he2 : Complex.exp (Complex.I / 2 * (decomp.alphaAngle e : ℂ) +
          Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ)) *
        Complex.exp (-Complex.I / 2 * (decomp.alphaAngle e : ℂ) -
          Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ)) = 1 := by
      rw [← Complex.exp_add, show Complex.I / 2 * (decomp.alphaAngle e : ℂ) +
        Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ) +
        (-Complex.I / 2 * (decomp.alphaAngle e : ℂ) -
          Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ)) = 0 by ring, Complex.exp_zero]
    linear_combination hcs +
      (Real.cos (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e / 2) : ℂ) ^ 2 *
        he1 +
      (Real.sin (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e / 2) : ℂ) ^ 2 *
        he2 -
      (Real.sin (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e / 2) : ℂ) ^ 2 *
        Complex.I_sq *
        (Complex.exp (Complex.I / 2 * (decomp.alphaAngle e : ℂ) +
          Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ)) *
        Complex.exp (-Complex.I / 2 * (decomp.alphaAngle e : ℂ) -
          Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ)))
  · have he : Complex.exp (-Complex.I / 2 * (decomp.alphaAngle e : ℂ)) *
        Complex.exp (Complex.I / 2 * (decomp.alphaAngle e : ℂ) +
          Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ)) =
        Complex.exp (Complex.I / 2 * (decomp.alphaAngle e : ℂ) +
          Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ)) *
        Complex.exp (Complex.I / 2 * ((-decomp.alphaAngle e : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination Complex.I *
      (Real.cos (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e / 2) : ℂ) *
      (Real.sin (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e / 2) : ℂ) * he
  · have he : Complex.exp (-Complex.I / 2 * (decomp.alphaAngle e : ℂ) -
          Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ)) *
        Complex.exp (-Complex.I / 2 * ((-decomp.alphaAngle e : ℝ) : ℂ)) =
        Complex.exp (Complex.I / 2 * (decomp.alphaAngle e : ℂ)) *
        Complex.exp (-Complex.I / 2 * (decomp.alphaAngle e : ℂ) -
          Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination -Complex.I *
      (Real.cos (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e / 2) : ℂ) *
      (Real.sin (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e / 2) : ℂ) * he
  · have he1 : Complex.exp (Complex.I / 2 * (decomp.alphaAngle e : ℂ)) *
        Complex.exp (Complex.I / 2 * ((-decomp.alphaAngle e : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, show Complex.I / 2 * (decomp.alphaAngle e : ℂ) +
        Complex.I / 2 * ((-decomp.alphaAngle e : ℝ) : ℂ) = 0 by push_cast; ring, Complex.exp_zero]
    have he2 : Complex.exp (-Complex.I / 2 * (decomp.alphaAngle e : ℂ) -
          Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ)) *
        Complex.exp (Complex.I / 2 * (decomp.alphaAngle e : ℂ) +
          Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ)) = 1 := by
      rw [← Complex.exp_add, show -Complex.I / 2 * (decomp.alphaAngle e : ℂ) -
        Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ) +
        (Complex.I / 2 * (decomp.alphaAngle e : ℂ) +
          Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ)) = 0 by ring, Complex.exp_zero]
    linear_combination hcs +
      (Real.cos (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e / 2) : ℂ) ^ 2 *
        he1 +
      (Real.sin (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e / 2) : ℂ) ^ 2 *
        he2 -
      (Real.sin (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e / 2) : ℂ) ^ 2 *
        Complex.I_sq *
        (Complex.exp (-Complex.I / 2 * (decomp.alphaAngle e : ℂ) -
          Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ)) *
        Complex.exp (Complex.I / 2 * (decomp.alphaAngle e : ℂ) +
          Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ)))

end SU2Connection

/-! ### 3. Covariant spinor sections and `ker(1 - Λ)` equivalence -/

section CovariantSections

variable {V : Type u} {G : SimpleGraph V} {Φ : G.SurfaceEmbedding.{u, w}}
  {htri : Φ.IsTriangulation} {ho : Φ.IsConsistentOrientation} {hsd : Φ.IsSimpleDual}
  {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ} {k : ℕ}

/-- A spinor section `ξ : Φ.Face → Fin 2 → ℂ` is *covariant* for `upsilonEdge decomp` if
`ξ e.snd = ξ e.fst ᵥ* upsilonEdge decomp e` along every dual dart `e`. -/
def IsCovariantSpinorSection
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (ξ : Φ.Face → Fin 2 → ℂ) : Prop :=
  ∀ e : Φ.dualGraph.Dart,
    ξ e.snd = Matrix.vecMul (ξ e.fst) (upsilonEdge decomp e : Matrix (Fin 2) (Fin 2) ℂ)

theorem isCovariantSpinorSection_def
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (ξ : Φ.Face → Fin 2 → ℂ) :
    IsCovariantSpinorSection decomp ξ =
      (∀ e : Φ.dualGraph.Dart,
        ξ e.snd = Matrix.vecMul (ξ e.fst) (upsilonEdge decomp e : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rfl

@[simp, grind =]
theorem isCovariantSpinorSection_iff
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (ξ : Φ.Face → Fin 2 → ℂ) :
    IsCovariantSpinorSection decomp ξ ↔
      ∀ e : Φ.dualGraph.Dart,
        ξ e.snd = Matrix.vecMul (ξ e.fst) (upsilonEdge decomp e : Matrix (Fin 2) (Fin 2) ℂ) :=
  Iff.rfl

/-- The complex vector space of covariant spinor sections of `upsilonEdge decomp`. -/
noncomputable def covariantSpinorSections
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k) :
    Submodule ℂ (Φ.Face → Fin 2 → ℂ) where
  carrier := {ξ | IsCovariantSpinorSection decomp ξ}
  add_mem' {ξ₁ ξ₂} h₁ h₂ e := by
    simp only [Pi.add_apply, Matrix.add_vecMul, h₁ e, h₂ e]
  zero_mem' e := by
    simp only [Pi.zero_apply, Matrix.zero_vecMul]
  smul_mem' c {ξ} h e := by
    simp only [Pi.smul_apply, Matrix.smul_vecMul, h e]

@[simp, grind =]
theorem mem_covariantSpinorSections_iff
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k) (ξ : Φ.Face → Fin 2 → ℂ) :
    ξ ∈ covariantSpinorSections decomp ↔ IsCovariantSpinorSection decomp ξ := Iff.rfl

private theorem cos_eq_half_exp (t : ℝ) :
    (Real.cos t : ℂ) =
      (Complex.exp (Complex.I * (t : ℂ)) + Complex.exp (-Complex.I * (t : ℂ))) / 2 := by
  rw [Complex.ofReal_cos, Complex.cos,
    show (t : ℂ) * Complex.I = Complex.I * (t : ℂ) by ring,
    show -(t : ℂ) * Complex.I = -Complex.I * (t : ℂ) by ring]

private theorem sin_eq_half_exp (t : ℝ) :
    (Real.sin t : ℂ) =
      (Complex.exp (Complex.I * (t : ℂ)) - Complex.exp (-Complex.I * (t : ℂ))) /
        (2 * Complex.I) := by
  rw [Complex.ofReal_sin, Complex.sin,
    show (t : ℂ) * Complex.I = Complex.I * (t : ℂ) by ring,
    show -(t : ℂ) * Complex.I = -Complex.I * (t : ℂ) by ring]
  have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp [hI]
  rw [show -(Complex.I * (t : ℂ)) = -Complex.I * (t : ℂ) by ring]
  linear_combination (Complex.exp (-Complex.I * (t : ℂ)) - Complex.exp (Complex.I * (t : ℂ))) *
    Complex.I_sq

/-- Forward covariance: every `φ ∈ ker(1 - Λ)` yields a covariant spinor section
`faceSpinorCoord decomp.toFaceIsometry k φ`. -/
theorem isCovariantSpinorSection_faceSpinorCoord_of_mem_ker
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (hori : IsOrientedImmersion Φ htri ho x n) {φ : (dualSubGraph Φ k).Dart → ℂ}
    (hker : (1 - subdividedLambda decomp) *ᵥ φ = 0) :
    IsCovariantSpinorSection decomp
      (faceSpinorCoord (hsd := hsd) decomp.toFaceIsometry k φ) := by
  rw [isCovariantSpinorSection_iff]
  intro e
  set ξ := faceSpinorCoord (hsd := hsd) decomp.toFaceIsometry k φ
  set ϑ := dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e
  set α := decomp.alphaAngle e
  set β₁ := decomp.toFaceIsometry.betaAngle hsd e
  set β₂ := decomp.toFaceIsometry.betaAngle hsd e.symm
  have hρ_ne : (decomp.toFaceIsometry.edgeRho hsd e : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (decomp.toFaceIsometry.edgeRho_pos hori hsd e).ne'
  have hρ_symm : decomp.toFaceIsometry.edgeRho hsd e.symm = decomp.toFaceIsometry.edgeRho hsd e :=
    decomp.toFaceIsometry.edgeRho_symm hori hsd e
  have hα_symm : decomp.alphaAngle e.symm = -α := decomp.alphaAngle_symm e
  have hϑ_symm : dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e.symm = ϑ :=
    dihedralAngle_symm _ _ _ _ _ _ e
  have hprop1 :
      (decomp.toFaceIsometry.edgeRho hsd e : ℂ) *
        (ξ e.fst 0 + ξ e.fst 1 * Complex.exp (-Complex.I * (β₁ : ℂ))) =
      Complex.exp (Complex.I / 2 * ((ϑ + α : ℝ) : ℂ)) *
        ((decomp.toFaceIsometry.edgeRho hsd e : ℂ) *
          (ξ e.snd 0 - ξ e.snd 1 * Complex.exp (-Complex.I * (β₂ : ℂ)))) := by
    have h := arm_propagation_of_mem_ker decomp hker e
    rw [face_spoke_eq_of_mem_ker decomp hori hker e,
      face_spoke_symm_eq_of_mem_ker decomp hori hker e.symm, hρ_symm] at h
    exact h
  have heq1 : ξ e.snd 0 - ξ e.snd 1 * Complex.exp (-Complex.I * (β₂ : ℂ)) =
      (ξ e.fst 0 + ξ e.fst 1 * Complex.exp (-Complex.I * (β₁ : ℂ))) *
        Complex.exp (Complex.I / 2 * ((-(ϑ + α) : ℝ) : ℂ)) := by
    have hcancel : ξ e.fst 0 + ξ e.fst 1 * Complex.exp (-Complex.I * (β₁ : ℂ)) =
        Complex.exp (Complex.I / 2 * ((ϑ + α : ℝ) : ℂ)) *
          (ξ e.snd 0 - ξ e.snd 1 * Complex.exp (-Complex.I * (β₂ : ℂ))) :=
      mul_left_cancel₀ hρ_ne (by linear_combination hprop1)
    have hinv : Complex.exp (Complex.I / 2 * ((ϑ + α : ℝ) : ℂ)) *
        Complex.exp (Complex.I / 2 * ((-(ϑ + α) : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, show Complex.I / 2 * ((ϑ + α : ℝ) : ℂ) +
        Complex.I / 2 * ((-(ϑ + α) : ℝ) : ℂ) = 0 by push_cast; ring, Complex.exp_zero]
    rw [hcancel, mul_right_comm, hinv, one_mul]
  have hprop2 :
      (decomp.toFaceIsometry.edgeRho hsd e : ℂ) *
        (ξ e.snd 0 + ξ e.snd 1 * Complex.exp (-Complex.I * (β₂ : ℂ))) =
      Complex.exp (Complex.I / 2 * ((ϑ - α : ℝ) : ℂ)) *
        ((decomp.toFaceIsometry.edgeRho hsd e : ℂ) *
          (ξ e.fst 0 - ξ e.fst 1 * Complex.exp (-Complex.I * (β₁ : ℂ)))) := by
    have h := arm_propagation_of_mem_ker decomp hker e.symm
    rw [Dart.symm_symm, hα_symm, hϑ_symm, face_spoke_eq_of_mem_ker decomp hori hker e.symm,
      face_spoke_symm_eq_of_mem_ker decomp hori hker e, hρ_symm] at h
    rw [show (ϑ + -α : ℝ) = ϑ - α by ring] at h
    exact h
  have heq2 : ξ e.snd 0 + ξ e.snd 1 * Complex.exp (-Complex.I * (β₂ : ℂ)) =
      (ξ e.fst 0 - ξ e.fst 1 * Complex.exp (-Complex.I * (β₁ : ℂ))) *
        Complex.exp (Complex.I / 2 * ((ϑ - α : ℝ) : ℂ)) := by
    have hcancel : ξ e.snd 0 + ξ e.snd 1 * Complex.exp (-Complex.I * (β₂ : ℂ)) =
        Complex.exp (Complex.I / 2 * ((ϑ - α : ℝ) : ℂ)) *
          (ξ e.fst 0 - ξ e.fst 1 * Complex.exp (-Complex.I * (β₁ : ℂ))) :=
      mul_left_cancel₀ hρ_ne (by linear_combination hprop2)
    rw [hcancel, mul_comm]
  set eϑp := Complex.exp (Complex.I * ((ϑ / 2 : ℝ) : ℂ))
  set eϑm := Complex.exp (-Complex.I * ((ϑ / 2 : ℝ) : ℂ))
  set eαm := Complex.exp (-Complex.I / 2 * (α : ℂ))
  set eαp := Complex.exp (Complex.I / 2 * (α : ℂ))
  set eβ₁m := Complex.exp (-Complex.I * (β₁ : ℂ))
  set eαβp := Complex.exp (Complex.I / 2 * (α : ℂ) + Complex.I * (β₁ : ℂ))
  have hcos : (Real.cos (ϑ / 2) : ℂ) = (eϑp + eϑm) / 2 := cos_eq_half_exp (ϑ / 2)
  have hsin : (Real.sin (ϑ / 2) : ℂ) = (eϑp - eϑm) / (2 * Complex.I) := sin_eq_half_exp (ϑ / 2)
  have hfac1 : Complex.exp (Complex.I / 2 * ((-(ϑ + α) : ℝ) : ℂ)) = eαm * eϑm := by
    dsimp only [eαm, eϑm]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hfac2 : Complex.exp (Complex.I / 2 * ((ϑ - α : ℝ) : ℂ)) = eαm * eϑp := by
    dsimp only [eαm, eϑp]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hI_ne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  ext j
  fin_cases j
  · change ξ e.snd 0 = _
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta,
      upsilonEdge_apply_zero_zero, upsilonEdge_apply_one_zero]
    have hsplit : Complex.exp (-Complex.I / 2 * (α : ℂ) - Complex.I * (β₁ : ℂ)) = eαm * eβ₁m := by
      dsimp only [eαm, eβ₁m]; rw [← Complex.exp_add]; congr 1; ring
    change ξ e.snd 0 =
      ξ e.fst 0 * (eαm * (Real.cos (ϑ / 2) : ℂ)) +
      ξ e.fst 1 * (-Complex.I * Complex.exp (-Complex.I / 2 * (α : ℂ) - Complex.I * (β₁ : ℂ)) *
        (Real.sin (ϑ / 2) : ℂ))
    rw [hsplit, hcos, hsin]
    have hadd : (2 : ℂ) * ξ e.snd 0 =
        (ξ e.fst 0 + ξ e.fst 1 * eβ₁m) * (eαm * eϑm) +
        (ξ e.fst 0 - ξ e.fst 1 * eβ₁m) * (eαm * eϑp) := by
      rw [← hfac1, ← hfac2]; linear_combination heq1 + heq2
    field_simp [hI_ne]
    linear_combination hadd
  · change ξ e.snd 1 = _
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.mk_one,
      upsilonEdge_apply_zero_one, upsilonEdge_apply_one_one]
    change ξ e.snd 1 =
      ξ e.fst 0 * (-Complex.I * eαβp * (Real.sin (ϑ / 2) : ℂ)) +
      ξ e.fst 1 * (eαp * (Real.cos (ϑ / 2) : ℂ))
    rw [hcos, hsin]
    have hsub : (2 : ℂ) * (ξ e.snd 1 * Complex.exp (-Complex.I * (β₂ : ℂ))) =
        (ξ e.fst 0 - ξ e.fst 1 * eβ₁m) * (eαm * eϑp) -
        (ξ e.fst 0 + ξ e.fst 1 * eβ₁m) * (eαm * eϑm) := by
      rw [← hfac1, ← hfac2]; linear_combination heq2 - heq1
    have hβ2_cancel : Complex.exp (-Complex.I * (β₂ : ℂ)) * Complex.exp (Complex.I * (β₂ : ℂ)) =
        1 := by
      rw [← Complex.exp_add, show -Complex.I * (β₂ : ℂ) + Complex.I * (β₂ : ℂ) = 0 by ring,
        Complex.exp_zero]
    have hβp : Complex.exp (Complex.I * (β₂ : ℂ)) =
        -Complex.exp (Complex.I * (α : ℂ) + Complex.I * (β₁ : ℂ)) :=
      exp_I_mul_betaAngle_symm decomp hori e
    have hcomb1 : eαm * Complex.exp (Complex.I * (β₂ : ℂ)) = -eαβp := by
      rw [hβp]; dsimp only [eαm, eαβp]; rw [mul_neg, ← Complex.exp_add]; congr 2; ring
    have hcomb2 : eβ₁m * eαm * Complex.exp (Complex.I * (β₂ : ℂ)) = -eαp := by
      rw [hβp]; dsimp only [eβ₁m, eαm, eαp]; rw [mul_neg, ← Complex.exp_add, ← Complex.exp_add]
      congr 2; ring
    have h2ξ : (2 : ℂ) * ξ e.snd 1 =
        ξ e.fst 0 * (eϑp - eϑm) * (-eαβp) + ξ e.fst 1 * (eϑp + eϑm) * eαp := by
      have hmul := congrArg (· * Complex.exp (Complex.I * (β₂ : ℂ))) hsub
      linear_combination hmul - 2 * ξ e.snd 1 * hβ2_cancel +
        ξ e.fst 0 * (eϑp - eϑm) * hcomb1 - ξ e.fst 1 * (eϑp + eϑm) * hcomb2
    field_simp [hI_ne]
    linear_combination h2ξ

/-- Reconstruct a dart vector `φ : (dualSubGraph Φ k).Dart → ℂ` from a spinor field `ξ` by
propagating `ρ_e (ξ^+_{e.fst} + ξ^-_{e.fst} e^{-i β_e})` along every subdivided dual arm. -/
noncomputable def reconstructEigenvec
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (ξ : Φ.Face → Fin 2 → ℂ) (d : (dualSubGraph Φ k).Dart) : ℂ :=
  let p := (armDartEquiv Φ k).symm d
  (armPrefixProd decomp p.1 p.2)⁻¹ *
    ((decomp.toFaceIsometry.edgeRho hsd p.1 : ℂ) *
      (ξ p.1.fst 0 +
        ξ p.1.fst 1 * Complex.exp (-Complex.I * (decomp.toFaceIsometry.betaAngle hsd p.1 : ℂ))))

private theorem reconstructEigenvec_armDart
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (ξ : Φ.Face → Fin 2 → ℂ) (e : Φ.dualGraph.Dart) (j : Fin (2 * k + 3)) :
    reconstructEigenvec decomp ξ (SubdividedPlanarDecomposition.armDart (k := k) e j) =
      (armPrefixProd decomp e j)⁻¹ *
        ((decomp.toFaceIsometry.edgeRho hsd e : ℂ) *
          (ξ e.fst 0 +
            ξ e.fst 1 *
              Complex.exp (-Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ)))) := by
  dsimp only [reconstructEigenvec]
  rw [armDartEquiv_symm_armDart]

@[simp, grind =]
theorem reconstructEigenvec_spoke
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (ξ : Φ.Face → Fin 2 → ℂ) (e : Φ.dualGraph.Dart) :
    reconstructEigenvec decomp ξ (faceSpokeDart Φ k e) =
      (decomp.toFaceIsometry.edgeRho hsd e : ℂ) *
        (ξ e.fst 0 +
          ξ e.fst 1 * Complex.exp (-Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ))) := by
  rw [faceSpokeDart_def, reconstructEigenvec_armDart, armPrefixProd_zero, inv_one, one_mul]

private theorem reconstructEigenvec_spoke_symm_of_covariant
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (hori : IsOrientedImmersion Φ htri ho x n) {ξ : Φ.Face → Fin 2 → ℂ}
    (hcov : IsCovariantSpinorSection decomp ξ) (e : Φ.dualGraph.Dart) :
    reconstructEigenvec decomp ξ (faceSpokeDart Φ k e.symm).symm =
      (decomp.toFaceIsometry.edgeRho hsd e.symm : ℂ) *
        (ξ e.snd 0 -
          ξ e.snd 1 *
            Complex.exp (-Complex.I * (decomp.toFaceIsometry.betaAngle hsd e.symm : ℂ))) := by
  have hlast : (faceSpokeDart Φ k e.symm).symm =
      SubdividedPlanarDecomposition.armDart (k := k) e (Fin.last (2 * k + 2)) := by
    rw [faceSpokeDart_symm_eq_armDart_last, Dart.symm_symm]
  rw [hlast, reconstructEigenvec_armDart, armPrefixProd_last, ← Complex.exp_neg,
    decomp.toFaceIsometry.edgeRho_symm hori hsd e]
  set ϑ := dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e
  set α := decomp.alphaAngle e
  set β₁ := decomp.toFaceIsometry.betaAngle hsd e
  set eϑp := Complex.exp (Complex.I * ((ϑ / 2 : ℝ) : ℂ))
  set eϑm := Complex.exp (-Complex.I * ((ϑ / 2 : ℝ) : ℂ))
  set eαm := Complex.exp (-Complex.I / 2 * (α : ℂ))
  set eαp := Complex.exp (Complex.I / 2 * (α : ℂ))
  set eβ₁m := Complex.exp (-Complex.I * (β₁ : ℂ))
  set eαβp := Complex.exp (Complex.I / 2 * (α : ℂ) + Complex.I * (β₁ : ℂ))
  set eαβm := Complex.exp (-Complex.I / 2 * (α : ℂ) - Complex.I * (β₁ : ℂ))
  have hξ0 : ξ e.snd 0 =
      ξ e.fst 0 * (eαm * (Real.cos (ϑ / 2) : ℂ)) +
      ξ e.fst 1 * (-Complex.I * eαβm * (Real.sin (ϑ / 2) : ℂ)) := by
    have h := congrFun ((isCovariantSpinorSection_iff decomp ξ).mp hcov e) 0
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two, upsilonEdge_apply_zero_zero,
      upsilonEdge_apply_one_zero] using h
  have hξ1 : ξ e.snd 1 =
      ξ e.fst 0 * (-Complex.I * eαβp * (Real.sin (ϑ / 2) : ℂ)) +
      ξ e.fst 1 * (eαp * (Real.cos (ϑ / 2) : ℂ)) := by
    have h := congrFun ((isCovariantSpinorSection_iff decomp ξ).mp hcov e) 1
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two, upsilonEdge_apply_zero_one,
      upsilonEdge_apply_one_one] using h
  have hβm := exp_neg_I_mul_betaAngle_symm decomp hori e
  have hcos : (Real.cos (ϑ / 2) : ℂ) = (eϑp + eϑm) / 2 := cos_eq_half_exp (ϑ / 2)
  have hsin : (Real.sin (ϑ / 2) : ℂ) = (eϑp - eϑm) / (2 * Complex.I) := sin_eq_half_exp (ϑ / 2)
  have hI_ne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hexp_lhs : Complex.exp (-(Complex.I / 2 * ((ϑ + α : ℝ) : ℂ))) = eαm * eϑm := by
    dsimp only [eαm, eϑm]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hsplit : eαβm = eαm * eβ₁m := by
    dsimp only [eαβm, eαm, eβ₁m]; rw [← Complex.exp_add]; congr 1; ring
  have hcomb1 : eαβp * (-Complex.exp (-Complex.I * (α : ℂ) - Complex.I * (β₁ : ℂ))) = -eαm := by
    dsimp only [eαβp, eαm]; rw [mul_neg, ← Complex.exp_add]; congr 2; ring
  have hcomb2 : eαp * (-Complex.exp (-Complex.I * (α : ℂ) - Complex.I * (β₁ : ℂ))) =
      -(eαm * eβ₁m) := by
    dsimp only [eαp, eαm, eβ₁m]; rw [mul_neg, ← Complex.exp_add, ← Complex.exp_add]
    congr 2; ring
  rw [hexp_lhs, hξ0, hξ1, hβm, hcos, hsin, hsplit]
  rw [mul_left_comm]
  congr 1
  have hrhs :
      (ξ e.fst 0 * (-Complex.I * eαβp * ((eϑp - eϑm) / (2 * Complex.I))) +
        ξ e.fst 1 * (eαp * ((eϑp + eϑm) / 2))) *
        -Complex.exp (-Complex.I * (α : ℂ) - Complex.I * (β₁ : ℂ)) =
      ξ e.fst 0 * (-Complex.I * (-eαm) * ((eϑp - eϑm) / (2 * Complex.I))) +
        ξ e.fst 1 * (-(eαm * eβ₁m) * ((eϑp + eϑm) / 2)) := by
    linear_combination
      ξ e.fst 0 * (-Complex.I * ((eϑp - eϑm) / (2 * Complex.I))) * hcomb1 +
      ξ e.fst 1 * ((eϑp + eϑm) / 2) * hcomb2
  rw [hrhs]
  field_simp [hI_ne]
  ring

/-- Backward reconstruction: every covariant spinor section `ξ` lifts via `reconstructEigenvec` to
an eigenvector in `ker(1 - Λ)`. -/
theorem reconstructEigenvec_mem_ker
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (hori : IsOrientedImmersion Φ htri ho x n) {ξ : Φ.Face → Fin 2 → ℂ}
    (hcov : IsCovariantSpinorSection decomp ξ) :
    (1 - subdividedLambda decomp) *ᵥ reconstructEigenvec decomp ξ = 0 := by
  rw [sub_mulVec, one_mulVec, sub_eq_zero]
  funext d
  obtain ⟨⟨e, j⟩, rfl⟩ := (armDartEquiv Φ k).surjective d
  rw [armDartEquiv_apply]
  refine Fin.lastCases ?_ ?_ j
  · have hlast : SubdividedPlanarDecomposition.armDart (k := k) e (Fin.last (2 * k + 2)) =
        (faceSpokeDart Φ k e.symm).symm := by
      rw [faceSpokeDart_symm_eq_armDart_last, Dart.symm_symm]
    rw [hlast, ← subdividedLambdaTilde_mulVec_apply,
      reconstructEigenvec_spoke_symm_of_covariant decomp hori hcov e]
    set u := e.snd
    let ψ : (dualSubGraph Φ k).Dart → ℂ :=
      ξ u 0 • phiPlus (hsd := hsd) decomp.toFaceIsometry k u +
      ξ u 1 • phiMinus (hsd := hsd) decomp.toFaceIsometry k u
    have hagree : ∀ d' : (dualSubGraph Φ k).Dart, d'.fst = Sum.inl u →
        reconstructEigenvec decomp ξ d' = ψ d' := by
      intro d' hd'
      rcases d' with ⟨⟨a, b⟩, hadj⟩
      change a = Sum.inl u at hd'; subst hd'
      rcases b with v | ⟨e', i₀⟩
      · exact ((dualSubGraph_adj_inl_inl Φ k u v).mp hadj).elim
      · obtain ⟨hu, hi0⟩ := (dualSubGraph_adj_inl_inr Φ k u e' i₀).mp hadj
        have hd'_eq : (⟨(Sum.inl u, Sum.inr (e', i₀)), hadj⟩ : (dualSubGraph Φ k).Dart) =
            faceSpokeDart Φ k e' := by
          apply Dart.ext; refine Prod.ext ?_ ?_
          · rw [faceSpokeDart_fst, hu]
          · rw [faceSpokeDart_snd]; exact congrArg (fun m ↦ Sum.inr (e', m)) (Fin.ext hi0)
        rw [hd'_eq, reconstructEigenvec_spoke]
        simp only [ψ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu,
          phiPlus_apply_spoke (hsd := hsd) decomp.toFaceIsometry k u e' hu,
          phiMinus_apply_spoke (hsd := hsd) decomp.toFaceIsometry k u e' hu]
        ring
    have hsum_eq :
        (subdividedLambdaTilde decomp *ᵥ reconstructEigenvec decomp ξ) (faceSpokeDart Φ k e.symm) =
        (subdividedLambdaTilde decomp *ᵥ ψ) (faceSpokeDart Φ k e.symm) := by
      rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun d' _ ↦ ?_
      by_cases h' : d'.fst = Sum.inl u
      · rw [hagree d' h']
      · rw [subdividedLambdaTilde_eq_zero_of_fst_ne decomp
          (by rw [faceSpokeDart_fst]; exact Ne.symm h'), zero_mul, zero_mul]
    rw [hsum_eq]
    have hact : subdividedLambdaTilde decomp *ᵥ ψ =
        ξ u 0 • phiPlus (hsd := hsd) decomp.toFaceIsometry k u -
        ξ u 1 • phiMinus (hsd := hsd) decomp.toFaceIsometry k u := by
      dsimp only [ψ]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        subdividedLambdaTilde_mulVec_phiPlus decomp hori u,
        subdividedLambdaTilde_mulVec_phiMinus decomp hori u, smul_neg, sub_eq_add_neg]
    rw [hact]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      phiPlus_apply_spoke (hsd := hsd) decomp.toFaceIsometry k u e.symm rfl,
      phiMinus_apply_spoke (hsd := hsd) decomp.toFaceIsometry k u e.symm rfl]
    ring
  · intro i
    rw [subdividedLambda_mulVec_armDart_castSucc, reconstructEigenvec_armDart,
      reconstructEigenvec_armDart, armPrefixProd_succ, mul_inv]
    have hstep : armStepFactor decomp e i * (armStepFactor decomp e i)⁻¹ = 1 :=
      mul_inv_cancel₀ (armStepFactor_ne_zero decomp e i)
    linear_combination -((armPrefixProd decomp e i.castSucc)⁻¹ *
      ((decomp.toFaceIsometry.edgeRho hsd e : ℂ) *
        (ξ e.fst 0 + ξ e.fst 1 *
          Complex.exp (-Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ))))) * hstep

private theorem reconstructEigenvec_faceSpinorCoord_of_mem_ker
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (hori : IsOrientedImmersion Φ htri ho x n) {φ : (dualSubGraph Φ k).Dart → ℂ}
    (hker : (1 - subdividedLambda decomp) *ᵥ φ = 0) :
    reconstructEigenvec decomp (faceSpinorCoord (hsd := hsd) decomp.toFaceIsometry k φ) = φ := by
  funext d
  obtain ⟨⟨e, j⟩, rfl⟩ := (armDartEquiv Φ k).surjective d
  rw [armDartEquiv_apply, reconstructEigenvec_armDart,
    ← face_spoke_eq_of_mem_ker decomp hori hker e, faceSpokeDart_def,
    arm_prefix_eq_of_mem_ker decomp hker e j,
    inv_mul_cancel_left₀ (armPrefixProd_ne_zero decomp e j)]

/-- **Main Section 2.3 Equivalence**: `ker(1 - Λ)` is canonically linearly isomorphic over `ℂ` to
the space of covariant spinor sections of the `SU(2)` connection `upsilonEdge decomp`. -/
noncomputable def kerOneSubLambdaEquivCovariantSections
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (hori : IsOrientedImmersion Φ htri ho x n) :
    LinearMap.ker (1 - subdividedLambda decomp).mulVecLin ≃ₗ[ℂ]
      covariantSpinorSections decomp where
  toFun φ :=
    ⟨faceSpinorCoord (hsd := hsd) decomp.toFaceIsometry k φ.1,
      isCovariantSpinorSection_faceSpinorCoord_of_mem_ker decomp hori φ.2⟩
  map_add' φ₁ φ₂ := by
    apply Subtype.ext; funext u j; fin_cases j
    · change faceSpinorCoord (hsd := hsd) decomp.toFaceIsometry k (φ₁.1 + φ₂.1) u 0 =
        faceSpinorCoord (hsd := hsd) decomp.toFaceIsometry k φ₁.1 u 0 +
        faceSpinorCoord (hsd := hsd) decomp.toFaceIsometry k φ₂.1 u 0
      simp only [faceSpinorCoord_zero, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
    · change faceSpinorCoord (hsd := hsd) decomp.toFaceIsometry k (φ₁.1 + φ₂.1) u 1 =
        faceSpinorCoord (hsd := hsd) decomp.toFaceIsometry k φ₁.1 u 1 +
        faceSpinorCoord (hsd := hsd) decomp.toFaceIsometry k φ₂.1 u 1
      simp only [faceSpinorCoord_one, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
  map_smul' c φ := by
    apply Subtype.ext; funext u j; fin_cases j
    · change faceSpinorCoord (hsd := hsd) decomp.toFaceIsometry k (c • φ.1) u 0 =
        c * faceSpinorCoord (hsd := hsd) decomp.toFaceIsometry k φ.1 u 0
      simp only [faceSpinorCoord_zero, Pi.smul_apply, smul_eq_mul]
      rw [← mul_div_assoc, Finset.mul_sum]
      refine congrArg (· / _) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    · change faceSpinorCoord (hsd := hsd) decomp.toFaceIsometry k (c • φ.1) u 1 =
        c * faceSpinorCoord (hsd := hsd) decomp.toFaceIsometry k φ.1 u 1
      simp only [faceSpinorCoord_one, Pi.smul_apply, smul_eq_mul]
      rw [← mul_div_assoc, Finset.mul_sum]
      refine congrArg (· / _) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  invFun ξ := ⟨reconstructEigenvec decomp ξ.1, reconstructEigenvec_mem_ker decomp hori ξ.2⟩
  left_inv φ := Subtype.ext (reconstructEigenvec_faceSpinorCoord_of_mem_ker decomp hori φ.2)
  right_inv ξ := by
    apply Subtype.ext; funext u j
    have hP_ne : (facePerimeter (hsd := hsd) decomp.toFaceIsometry u : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (facePerimeter_pos decomp.toFaceIsometry hori u).ne'
    have hsum_dart : ∀ (f : (dualSubGraph Φ k).Dart → ℂ),
        (∀ d : (dualSubGraph Φ k).Dart, d.fst ≠ Sum.inl u → f d = 0) →
        ∑ d : (dualSubGraph Φ k).Dart, f d =
          ∑ i : Fin 3, f (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i)) := by
      intro f hf
      rw [← Fintype.sum_equiv (armDartEquiv Φ k) _ _ (fun p ↦ by rw [armDartEquiv_apply]),
        Fintype.sum_prod_type]
      have hinner : ∀ e : Φ.dualGraph.Dart,
          ∑ r : Fin (2 * k + 3), f (SubdividedPlanarDecomposition.armDart (k := k) e r) =
            f (faceSpokeDart Φ k e) := by
        intro e
        rw [Fin.sum_univ_succ, ← faceSpokeDart_def]
        have htail : ∑ r : Fin (2 * k + 2),
            f (SubdividedPlanarDecomposition.armDart (k := k) e r.succ) = 0 := by
          refine Finset.sum_eq_zero fun r _ ↦ hf _ ?_
          rw [SubdividedPlanarDecomposition.armDart_def]
          dsimp only
          have hr := r.isLt
          by_cases h1 : r.1 + 1 ≤ k + 1
          · rw [armVertex_eq_inr_left e (by simp) (by simp; omega)]; exact Sum.inr_ne_inl
          · rw [armVertex_eq_inr_right e (by simp; omega) (by simp; omega)]; exact Sum.inr_ne_inl
        rw [htail, add_zero]
      simp_rw [hinner]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun e : Φ.dualGraph.Dart ↦ e.fst = u) (fun e ↦ f (faceSpokeDart Φ k e))]
      have hzero : ∑ e ∈ Finset.univ.filter (fun e : Φ.dualGraph.Dart ↦ ¬ e.fst = u),
          f (faceSpokeDart Φ k e) = 0 := by
        refine Finset.sum_eq_zero fun e he ↦ hf _ ?_
        rw [faceSpokeDart_fst]
        exact fun h ↦ (Finset.mem_filter.mp he).2 (Sum.inl.inj h)
      rw [hzero, add_zero]
      have hset : Finset.univ.filter (fun e : Φ.dualGraph.Dart ↦ e.fst = u) =
          Finset.univ.image (faceDualDart Φ htri ho hsd u) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hu
          obtain ⟨i, hi⟩ := exists_faceDualDart_of_fst (htri := htri) (ho := ho) (hsd := hsd) hu
          exact ⟨i, hi⟩
        · rintro ⟨i, rfl⟩; exact faceDualDart_fst u i
      rw [hset, Finset.sum_image (fun a _ b _ h ↦ faceDualDart_injective Φ htri ho hsd u h)]
    have hpp : ∑ i : Fin 3,
        star (phiPlus (hsd := hsd) decomp.toFaceIsometry k u
            (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))) *
          phiPlus (hsd := hsd) decomp.toFaceIsometry k u
            (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i)) =
        (facePerimeter (hsd := hsd) decomp.toFaceIsometry u : ℂ) := by
      rw [← hsum_dart (fun d ↦ star (phiPlus (hsd := hsd) decomp.toFaceIsometry k u d) *
          phiPlus (hsd := hsd) decomp.toFaceIsometry k u d)
        (fun d hd ↦ by
          rw [phiPlus_apply_of_fst_ne (hsd := hsd) decomp.toFaceIsometry k u hd, star_zero,
            zero_mul])]
      exact phiPlus_dot_phiPlus decomp.toFaceIsometry hori u
    have hmm : ∑ i : Fin 3,
        star (phiMinus (hsd := hsd) decomp.toFaceIsometry k u
            (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))) *
          phiMinus (hsd := hsd) decomp.toFaceIsometry k u
            (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i)) =
        (facePerimeter (hsd := hsd) decomp.toFaceIsometry u : ℂ) := by
      rw [← hsum_dart (fun d ↦ star (phiMinus (hsd := hsd) decomp.toFaceIsometry k u d) *
          phiMinus (hsd := hsd) decomp.toFaceIsometry k u d)
        (fun d hd ↦ by
          rw [phiMinus_apply_of_fst_ne (hsd := hsd) decomp.toFaceIsometry k u hd, star_zero,
            zero_mul])]
      exact phiMinus_dot_phiMinus decomp.toFaceIsometry hori u
    have hpm : ∑ i : Fin 3,
        star (phiPlus (hsd := hsd) decomp.toFaceIsometry k u
            (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))) *
          phiMinus (hsd := hsd) decomp.toFaceIsometry k u
            (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i)) = 0 := by
      rw [← hsum_dart (fun d ↦ star (phiPlus (hsd := hsd) decomp.toFaceIsometry k u d) *
          phiMinus (hsd := hsd) decomp.toFaceIsometry k u d)
        (fun d hd ↦ by
          rw [phiPlus_apply_of_fst_ne (hsd := hsd) decomp.toFaceIsometry k u hd, star_zero,
            zero_mul])]
      exact phiPlus_dot_phiMinus decomp.toFaceIsometry hori u
    have hmp : ∑ i : Fin 3,
        star (phiMinus (hsd := hsd) decomp.toFaceIsometry k u
            (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))) *
          phiPlus (hsd := hsd) decomp.toFaceIsometry k u
            (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i)) = 0 := by
      have hs := congrArg star hpm
      rw [star_sum, star_zero] at hs
      simpa only [star_mul', star_star, mul_comm] using hs
    have hval : ∀ i : Fin 3,
        reconstructEigenvec decomp ξ.1 (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i)) =
          ξ.1 u 0 * phiPlus (hsd := hsd) decomp.toFaceIsometry k u
              (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i)) +
          ξ.1 u 1 * phiMinus (hsd := hsd) decomp.toFaceIsometry k u
              (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i)) := fun i ↦ by
      rw [reconstructEigenvec_spoke, faceDualDart_fst,
        phiPlus_apply_spoke (hsd := hsd) decomp.toFaceIsometry k u _ (faceDualDart_fst u i),
        phiMinus_apply_spoke (hsd := hsd) decomp.toFaceIsometry k u _ (faceDualDart_fst u i)]
      ring
    fin_cases j
    · change faceSpinorCoord (hsd := hsd) decomp.toFaceIsometry k
          (reconstructEigenvec decomp ξ.1) u 0 = ξ.1 u 0
      rw [faceSpinorCoord_zero]
      have hsum :
          ∑ i : Fin 3,
              star (phiPlus (hsd := hsd) decomp.toFaceIsometry k u
                (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))) *
              reconstructEigenvec decomp ξ.1
                (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i)) =
            ξ.1 u 0 * (facePerimeter (hsd := hsd) decomp.toFaceIsometry u : ℂ) := by
        calc _ = ∑ i : Fin 3,
              (ξ.1 u 0 * (star (phiPlus (hsd := hsd) decomp.toFaceIsometry k u
                  (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))) *
                phiPlus (hsd := hsd) decomp.toFaceIsometry k u
                  (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))) +
               ξ.1 u 1 * (star (phiPlus (hsd := hsd) decomp.toFaceIsometry k u
                  (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))) *
                phiMinus (hsd := hsd) decomp.toFaceIsometry k u
                  (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i)))) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hval i]; ring
          _ = ξ.1 u 0 * (facePerimeter (hsd := hsd) decomp.toFaceIsometry u : ℂ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hpp, hpm,
              mul_zero, add_zero]
      rw [hsum, mul_div_cancel_right₀ _ hP_ne]
    · change faceSpinorCoord (hsd := hsd) decomp.toFaceIsometry k
          (reconstructEigenvec decomp ξ.1) u 1 = ξ.1 u 1
      rw [faceSpinorCoord_one]
      have hsum :
          ∑ i : Fin 3,
              star (phiMinus (hsd := hsd) decomp.toFaceIsometry k u
                (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))) *
              reconstructEigenvec decomp ξ.1
                (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i)) =
            ξ.1 u 1 * (facePerimeter (hsd := hsd) decomp.toFaceIsometry u : ℂ) := by
        calc _ = ∑ i : Fin 3,
              (ξ.1 u 0 * (star (phiMinus (hsd := hsd) decomp.toFaceIsometry k u
                  (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))) *
                phiPlus (hsd := hsd) decomp.toFaceIsometry k u
                  (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))) +
               ξ.1 u 1 * (star (phiMinus (hsd := hsd) decomp.toFaceIsometry k u
                  (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))) *
                phiMinus (hsd := hsd) decomp.toFaceIsometry k u
                  (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i)))) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hval i]; ring
          _ = ξ.1 u 1 * (facePerimeter (hsd := hsd) decomp.toFaceIsometry u : ℂ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hmp, hmm,
              mul_zero, zero_add]
      rw [hsum, mul_div_cancel_right₀ _ hP_ne]

/-- Under a flat `SU(2)` connection on a connected dual graph, specifying a spinor value `ξ₀` at
any base face `u₀` uniquely determines a global covariant spinor section. -/
theorem existsUnique_isCovariantSpinorSection_of_isFlatConnection
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (hconn : Φ.dualGraph.Connected)
    (hflat : SimpleGraph.IsFlatConnection Φ.dualGraph (upsilonEdge decomp))
    (u₀ : Φ.Face) (ξ₀ : Fin 2 → ℂ) :
    ∃! ξ : Φ.Face → Fin 2 → ℂ, ξ u₀ = ξ₀ ∧ IsCovariantSpinorSection decomp ξ := by
  let instAction : MulAction TauCeti.SU2ᵐᵒᵖ (Fin 2 → ℂ) :=
    { smul := fun g v ↦
        Matrix.vecMul v ((MulOpposite.unop g : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)
      one_smul := fun v ↦ by
        change Matrix.vecMul v ((1 : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) = v
        simp [Matrix.vecMul_one]
      mul_smul := fun g₁ g₂ v ↦ by
        change Matrix.vecMul v
            ((MulOpposite.unop g₂ * MulOpposite.unop g₁ : TauCeti.SU2) :
              Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.vecMul
            (Matrix.vecMul v ((MulOpposite.unop g₂ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ))
            ((MulOpposite.unop g₁ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)
        simp [Matrix.vecMul_vecMul] }
  obtain ⟨ξ, ⟨h0, hcov⟩, huniq⟩ :=
    @SimpleGraph.existsUnique_covariant_action_section_of_isFlatConnection
      _ Φ.dualGraph TauCeti.SU2 _ (Fin 2 → ℂ) instAction (upsilonEdge decomp) hconn hflat u₀ ξ₀
  exact ⟨ξ, ⟨h0, (isCovariantSpinorSection_iff decomp ξ).mpr hcov⟩,
    fun ξ' ⟨h0', hcov'⟩ ↦ huniq ξ' ⟨h0', (isCovariantSpinorSection_iff decomp ξ').mp hcov'⟩⟩

/-- Evaluation at a base face `u₀` gives a `ℂ`-linear isomorphism between covariant spinor
sections and `ℂ²` whenever `upsilonEdge decomp` is flat on a connected dual graph. -/
noncomputable def covariantSpinorSectionsEquivOfFlat
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (hconn : Φ.dualGraph.Connected)
    (hflat : SimpleGraph.IsFlatConnection Φ.dualGraph (upsilonEdge decomp))
    (u₀ : Φ.Face) :
    covariantSpinorSections decomp ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  LinearEquiv.ofBijective
    { toFun := fun ξ ↦ ξ.1 u₀
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ⟨fun ξ₁ ξ₂ h ↦ by
      obtain ⟨_, _, huniq⟩ := existsUnique_isCovariantSpinorSection_of_isFlatConnection
        decomp hconn hflat u₀ (ξ₁.1 u₀)
      exact Subtype.ext ((huniq ξ₁.1 ⟨rfl, ξ₁.2⟩).trans (huniq ξ₂.1 ⟨h.symm, ξ₂.2⟩).symm),
     fun ξ₀ ↦ by
      obtain ⟨ξ, ⟨h0, hcov⟩, _⟩ := existsUnique_isCovariantSpinorSection_of_isFlatConnection
        decomp hconn hflat u₀ ξ₀
      exact ⟨⟨ξ, hcov⟩, h0⟩⟩

/-- **Flat-connection kernel isomorphism**: when `upsilonEdge decomp` is flat on a connected dual
graph, `ker(1 - Λ)` is linearly isomorphic over `ℂ` to `ℂ²`. -/
noncomputable def kerOneSubLambdaEquivSpinorOfFlat
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (hori : IsOrientedImmersion Φ htri ho x n)
    (hconn : Φ.dualGraph.Connected)
    (hflat : SimpleGraph.IsFlatConnection Φ.dualGraph (upsilonEdge decomp))
    (u₀ : Φ.Face) :
    LinearMap.ker (1 - subdividedLambda decomp).mulVecLin ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  (kerOneSubLambdaEquivCovariantSections decomp hori).trans
    (covariantSpinorSectionsEquivOfFlat decomp hconn hflat u₀)

end CovariantSections

end Papers.arxiv_2409_19639
