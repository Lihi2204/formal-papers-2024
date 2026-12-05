/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anar Dosi, "Taylor spectrum of a Banach
   module over the quantum plane", arXiv:2412.04824, https://arxiv.org/abs/2412.04824. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_04824.Defs
public import PaperLib.Analysis.Spectral.BanachComplexSpectrum
import TauCeti.Analysis.Normed.Operator.ApproximatePointSpectrum
import TauCeti.Analysis.Fredholm.ClosedRange

/-!
# The $q$-Projection Property, Compactness, and Non-Emptiness of the Joint Spectrum

Formalization of Section 4 (`The pseudo-commuting pairs of operators`) of Anar Dosi,
"Taylor spectrum of a Banach module over the quantum plane" (`arXiv:2412.04824v1`):
- Left spectrum of pseudo-commuting pairs `T ∘ S = S ∘ C`: inclusion in `σ(T) ∪ σ(C)`,
  vanishing when `S` is invertible, and power/polynomial pseudo-commutation laws.
- Explicit complex isomorphisms between the quantum Koszul complex on the axes `ℂ_x`, `ℂ_y`
  and the left/right complexes `ℒ_λ(T, S)`, `ℛ_μ(T, S)`, yielding compactness of
  `σ_l(T, S)`, `σ_r(T, S)`, `σ_x(T, S)`, `σ_y(T, S)`, `σ(T, S)` and the $q$-projection property.
- Non-emptiness of `σ(T, S)` when `‖q‖ ≠ 1` (and `‖q‖ = 1` when `T`, `S` are both invertible),
  together with the slice non-emptiness criteria when `0 ∈ σ(T)` or `0 ∈ σ(S)`.

## Source correspondence
`main.tex` (lines 673–1078): `lTSsp`, `lemSpLR`, `propNVs`,
and Remark 4.1.
-/

public section

open Filter Topology
open scoped Pointwise

namespace Papers.arxiv_2412_04824

section SpectraMembership

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℂ X]

/-- Definitional characterization of `pseudoCommutingSpectrum`. -/
theorem pseudoCommutingSpectrum_def (T S C : X →L[ℂ] X) (hcomm : T.comp S = S.comp C) :
    pseudoCommutingSpectrum T S C hcomm =
      BanachComplex.taylorSpectrum (pseudoCommutingComplex T S C hcomm) := by
  ext lam
  simp [BanachComplex.mem_taylorSpectrum_iff]

/-- Membership characterization of `leftSpectrum`. -/
@[simp] theorem mem_leftSpectrum_iff (q : ℂ) (T S : X →L[ℂ] X)
    (hTS : T.comp S = q⁻¹ • S.comp T) (lam : ℂ) :
    lam ∈ leftSpectrum q T S hTS ↔ ¬ (leftComplex q T S hTS lam).IsExact := by
  rw [leftSpectrum_def, BanachComplex.mem_taylorSpectrum_iff]

/-- Membership characterization of `rightSpectrum`. -/
@[simp] theorem mem_rightSpectrum_iff (q : ℂ) (T S : X →L[ℂ] X)
    (hTS : T.comp S = q⁻¹ • S.comp T) (hq0 : q ≠ 0) (mu : ℂ) :
    mu ∈ rightSpectrum q T S hTS hq0 ↔ ¬ (rightComplex q T S hTS hq0 mu).IsExact := by
  rw [rightSpectrum_def, BanachComplex.mem_taylorSpectrum_iff]

/-- Membership characterization of `sigmaX`. -/
theorem mem_sigmaX_iff (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (hq0 : q ≠ 0) (z : ℂ × ℂ) :
    z ∈ sigmaX q T S hTS hq0 ↔ z ∈ jointSpectrum q T S hTS hq0 ∧ z.2 = 0 := by
  rw [sigmaX_def, Set.mem_inter_iff, mem_cx_iff]

/-- Membership characterization of `sigmaY`. -/
theorem mem_sigmaY_iff (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (hq0 : q ≠ 0) (z : ℂ × ℂ) :
    z ∈ sigmaY q T S hTS hq0 ↔ z ∈ jointSpectrum q T S hTS hq0 ∧ z.1 = 0 := by
  rw [sigmaY_def, Set.mem_inter_iff, mem_cy_iff]

end SpectraMembership

section PseudoCommuting

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℂ X]

private lemma pseudo_comm_sub_smul (T S C : X →L[ℂ] X) (hcomm : T.comp S = S.comp C) (lam : ℂ) :
    (lam • (1 : X →L[ℂ] X) - T).comp S = S.comp (lam • (1 : X →L[ℂ] X) - C) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hc := DFunLike.congr_fun hcomm x
  simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply, one_apply_eq_self] at hc ⊢
  rw [map_sub, map_smul, hc]

/-- If `(T, S)` is a pseudo-commuting pair with `T ∘ S = S ∘ C`, then its left spectrum is
contained in `spectrum ℂ T ∪ spectrum ℂ C`. -/
theorem pseudoCommutingSpectrum_subset_union (T S C : X →L[ℂ] X)
    (hcomm : T.comp S = S.comp C) :
    pseudoCommutingSpectrum T S C hcomm ⊆ spectrum ℂ T ∪ spectrum ℂ C := by
  intro lam hlam
  by_contra hnot
  simp only [Set.mem_union, not_or, spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hnot
  rcases hnot with ⟨huT, huC⟩
  let uT := huT.unit
  let uC := huC.unit
  have hlin : (uT : X →L[ℂ] X) * S = S * (uC : X →L[ℂ] X) := by
    rw [huT.unit_spec, huC.unit_spec]
    simpa only [ContinuousLinearMap.mul_def] using pseudo_comm_sub_smul T S C hcomm lam
  have hinv : S * (↑uC⁻¹ : X →L[ℂ] X) = (↑uT⁻¹ : X →L[ℂ] X) * S := by
    calc S * (↑uC⁻¹ : X →L[ℂ] X)
      _ = ((↑uT⁻¹ : X →L[ℂ] X) * (uT : X →L[ℂ] X)) * (S * (↑uC⁻¹ : X →L[ℂ] X)) := by simp
      _ = (↑uT⁻¹ : X →L[ℂ] X) * (((uT : X →L[ℂ] X) * S) * (↑uC⁻¹ : X →L[ℂ] X)) := by
          simp only [mul_assoc]
      _ = (↑uT⁻¹ : X →L[ℂ] X) * ((S * (uC : X →L[ℂ] X)) * (↑uC⁻¹ : X →L[ℂ] X)) := by rw [hlin]
      _ = (↑uT⁻¹ : X →L[ℂ] X) * S := by simp [mul_assoc]
  refine ((mem_pseudoCommutingSpectrum_iff T S C hcomm lam).mp hlam) ?_
  rw [BanachComplex.ThreeTermComplex.isExact_def]
  refine ⟨fun x₁ x₂ hx ↦ ?_,
    le_antisymm (pseudoCommutingComplex T S C hcomm lam).range_d0_le_ker_d1 fun p hp ↦ ?_,
    fun y ↦ ?_⟩
  · have h2 : (uC : X →L[ℂ] X) x₁ = (uC : X →L[ℂ] X) x₂ := by
      have hsnd := congrArg Prod.snd hx
      simp only [pseudoCommutingComplex_d0] at hsnd
      rw [huC.unit_spec, sub_apply, smul_apply, one_apply_eq_self]
      exact hsnd
    have h1 := congrArg (fun z ↦ (↑uC⁻¹ : X →L[ℂ] X) z) h2
    have hl (x : X) : (↑uC⁻¹ : X →L[ℂ] X) ((uC : X →L[ℂ] X) x) = x := by
      rw [← mul_apply_eq_comp]; simp
    simpa [hl] using h1
  · rcases p with ⟨ξ, η⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, pseudoCommutingComplex_d1] at hp
    have huTξ : (uT : X →L[ℂ] X) ξ = S η := by
      rw [huT.unit_spec, sub_apply, smul_apply, one_apply_eq_self]
      exact sub_eq_zero.mp hp
    have hξ : ξ = S ((↑uC⁻¹ : X →L[ℂ] X) η) := by
      have h1 := congrArg (fun z ↦ (↑uT⁻¹ : X →L[ℂ] X) z) huTξ
      have hl : (↑uT⁻¹ : X →L[ℂ] X) ((uT : X →L[ℂ] X) ξ) = ξ := by
        rw [← mul_apply_eq_comp]; simp
      have hr : (↑uT⁻¹ : X →L[ℂ] X) (S η) = S ((↑uC⁻¹ : X →L[ℂ] X) η) := by
        rw [← mul_apply_eq_comp, ← hinv, mul_apply_eq_comp]
      rw [hl, hr] at h1
      exact h1
    refine ⟨(↑uC⁻¹ : X →L[ℂ] X) η, ?_⟩
    change (pseudoCommutingComplex T S C hcomm lam).d0 ((↑uC⁻¹ : X →L[ℂ] X) η) = (ξ, η)
    rw [pseudoCommutingComplex_d0]
    refine Prod.ext hξ.symm ?_
    dsimp only
    have huc : lam • (↑uC⁻¹ : X →L[ℂ] X) η - C ((↑uC⁻¹ : X →L[ℂ] X) η) =
        (uC : X →L[ℂ] X) ((↑uC⁻¹ : X →L[ℂ] X) η) := by
      rw [huC.unit_spec, sub_apply, smul_apply, one_apply_eq_self]
    rw [huc, ← mul_apply_eq_comp]; simp
  · refine ⟨((↑uT⁻¹ : X →L[ℂ] X) y, 0), ?_⟩
    rw [pseudoCommutingComplex_d1, map_zero, sub_zero]
    have hsub : lam • (↑uT⁻¹ : X →L[ℂ] X) y - T ((↑uT⁻¹ : X →L[ℂ] X) y) =
        (uT : X →L[ℂ] X) ((↑uT⁻¹ : X →L[ℂ] X) y) := by
      rw [huT.unit_spec, sub_apply, smul_apply, one_apply_eq_self]
    rw [hsub, ← mul_apply_eq_comp]; simp

/-- If `(T, S)` is a pseudo-commuting pair with `T ∘ S = S ∘ C` and `S` is invertible, then its
left spectrum is empty. -/
theorem pseudoCommutingSpectrum_eq_empty_of_isUnit (T S C : X →L[ℂ] X)
    (hcomm : T.comp S = S.comp C) (hS : IsUnit S) :
    pseudoCommutingSpectrum T S C hcomm = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun lam hlam ↦ ?_
  refine ((mem_pseudoCommutingSpectrum_iff T S C hcomm lam).mp hlam) ?_
  let uS := hS.unit
  have hlin : (lam • (1 : X →L[ℂ] X) - T) * S = S * (lam • (1 : X →L[ℂ] X) - C) := by
    simpa only [ContinuousLinearMap.mul_def] using pseudo_comm_sub_smul T S C hcomm lam
  have hinv : (↑uS⁻¹ : X →L[ℂ] X) * (lam • (1 : X →L[ℂ] X) - T) =
      (lam • (1 : X →L[ℂ] X) - C) * (↑uS⁻¹ : X →L[ℂ] X) := by
    calc (↑uS⁻¹ : X →L[ℂ] X) * (lam • 1 - T)
      _ = (↑uS⁻¹ : X →L[ℂ] X) * ((lam • 1 - T) * ((uS : X →L[ℂ] X) * ↑uS⁻¹)) := by simp
      _ = (↑uS⁻¹ : X →L[ℂ] X) * (((lam • 1 - T) * S) * ↑uS⁻¹) := by
          simp only [mul_assoc, uS, hS.unit_spec]
      _ = (↑uS⁻¹ : X →L[ℂ] X) * ((S * (lam • 1 - C)) * ↑uS⁻¹) := by rw [hlin]
      _ = ((↑uS⁻¹ : X →L[ℂ] X) * (uS : X →L[ℂ] X)) * ((lam • 1 - C) * ↑uS⁻¹) := by
          simp only [mul_assoc, uS, hS.unit_spec]
      _ = (lam • 1 - C) * (↑uS⁻¹ : X →L[ℂ] X) := by simp
  rw [BanachComplex.ThreeTermComplex.isExact_def]
  refine ⟨fun x₁ x₂ hx ↦ ?_,
    le_antisymm (pseudoCommutingComplex T S C hcomm lam).range_d0_le_ker_d1 fun p hp ↦ ?_,
    fun y ↦ ?_⟩
  · have h1 := congrArg (fun z ↦ (↑uS⁻¹ : X →L[ℂ] X) z) (congrArg Prod.fst hx)
    have hl (x : X) : (↑uS⁻¹ : X →L[ℂ] X) (S x) = x := by
      change (↑uS⁻¹ : X →L[ℂ] X) ((uS : X →L[ℂ] X) x) = x
      rw [← mul_apply_eq_comp]; simp
    simpa [hl] using h1
  · rcases p with ⟨ζ, η⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, pseudoCommutingComplex_d1] at hp
    have hSη : S η = (lam • (1 : X →L[ℂ] X) - T) ζ := by
      rw [sub_apply, smul_apply, one_apply_eq_self]
      exact (sub_eq_zero.mp hp).symm
    have hη : η = (lam • (1 : X →L[ℂ] X) - C) ((↑uS⁻¹ : X →L[ℂ] X) ζ) := by
      have h1 := congrArg (fun z ↦ (↑uS⁻¹ : X →L[ℂ] X) z) hSη
      have hl : (↑uS⁻¹ : X →L[ℂ] X) (S η) = η := by
        change (↑uS⁻¹ : X →L[ℂ] X) ((uS : X →L[ℂ] X) η) = η
        rw [← mul_apply_eq_comp]; simp
      have hr : (↑uS⁻¹ : X →L[ℂ] X) ((lam • (1 : X →L[ℂ] X) - T) ζ) =
          (lam • (1 : X →L[ℂ] X) - C) ((↑uS⁻¹ : X →L[ℂ] X) ζ) := by
        rw [← mul_apply_eq_comp, hinv, mul_apply_eq_comp]
      rw [hl, hr] at h1
      exact h1
    refine ⟨(↑uS⁻¹ : X →L[ℂ] X) ζ, ?_⟩
    change (pseudoCommutingComplex T S C hcomm lam).d0 ((↑uS⁻¹ : X →L[ℂ] X) ζ) = (ζ, η)
    rw [pseudoCommutingComplex_d0]
    refine Prod.ext ?_ ?_
    · dsimp only
      change (uS : X →L[ℂ] X) ((↑uS⁻¹ : X →L[ℂ] X) ζ) = ζ
      rw [← mul_apply_eq_comp]; simp
    · simpa [sub_apply, smul_apply, one_apply_eq_self] using hη.symm
  · refine ⟨(0, -((↑uS⁻¹ : X →L[ℂ] X) y)), ?_⟩
    rw [pseudoCommutingComplex_d1, smul_zero, map_zero, sub_self, zero_sub, map_neg, neg_neg]
    change (uS : X →L[ℂ] X) ((↑uS⁻¹ : X →L[ℂ] X) y) = y
    rw [← mul_apply_eq_comp]; simp

/-- Power pseudo-commutation on the left: `T ^ k ∘ S = (q⁻¹) ^ k • S ∘ T ^ k`. -/
theorem pow_left_pseudoComm (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (k : ℕ) : (T ^ k).comp S = (q⁻¹) ^ k • S.comp (T ^ k) := by
  simp only [← ContinuousLinearMap.mul_def] at hTS ⊢
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, mul_assoc, hTS, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc,
        smul_smul, pow_succ', mul_assoc]

/-- Power pseudo-commutation on the right: `T ∘ S ^ k = (q⁻¹) ^ k • S ^ k ∘ T`. -/
theorem pow_right_pseudoComm (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (k : ℕ) : T.comp (S ^ k) = (q⁻¹) ^ k • (S ^ k).comp T := by
  simp only [← ContinuousLinearMap.mul_def] at hTS ⊢
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', ← mul_assoc, hTS, smul_mul_assoc, mul_assoc, ih, mul_smul_comm,
        smul_smul, pow_succ', ← mul_assoc]

/-- Symmetric power pseudo-commutation when `q ≠ 0`: `S ^ k ∘ T = q ^ k • T ∘ S ^ k`. -/
theorem pow_right_pseudoComm_symm {q : ℂ} (hq0 : q ≠ 0) (T S : X →L[ℂ] X)
    (hTS : T.comp S = q⁻¹ • S.comp T) (k : ℕ) :
    (S ^ k).comp T = q ^ k • T.comp (S ^ k) := by
  have hST : S.comp T = (q⁻¹)⁻¹ • T.comp S := by
    rw [inv_inv, hTS, smul_smul, mul_inv_cancel₀ hq0, one_smul]
  simpa using pow_left_pseudoComm (q⁻¹) S T hST k

/-- Polynomial pseudo-commutation: `p(T) ∘ S = S ∘ p(q⁻¹ • T)`. -/
theorem aeval_comp_eq_of_pseudoComm (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T)
    (p : Polynomial ℂ) :
    (Polynomial.aeval T p).comp S = S.comp (Polynomial.aeval (q⁻¹ • T) p) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
      simp only [map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hp₁, hp₂]
  | monomial n a =>
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, smul_pow, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
        pow_left_pseudoComm q T S hTS n, smul_comm a]

/-- Rescaled polynomial pseudo-commutation when `q ≠ 0`: `p(q • T) ∘ S = S ∘ p(T)`. -/
theorem aeval_smul_comp_eq_of_pseudoComm {q : ℂ} (hq0 : q ≠ 0) (T S : X →L[ℂ] X)
    (hTS : T.comp S = q⁻¹ • S.comp T) (p : Polynomial ℂ) :
    (Polynomial.aeval (q • T) p).comp S = S.comp (Polynomial.aeval T p) := by
  have hqTS : (q • T).comp S = q⁻¹ • S.comp (q • T) := by
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hTS, smul_comm]
  have h := aeval_comp_eq_of_pseudoComm q (q • T) S hqTS p
  rwa [smul_smul, inv_mul_cancel₀ hq0, one_smul] at h

/-- Flipped polynomial pseudo-commutation when `q ≠ 0`: `p(S) ∘ T = T ∘ p(q • S)`. -/
theorem aeval_right_comp_eq_of_pseudoComm {q : ℂ} (hq0 : q ≠ 0) (T S : X →L[ℂ] X)
    (hTS : T.comp S = q⁻¹ • S.comp T) (p : Polynomial ℂ) :
    (Polynomial.aeval S p).comp T = T.comp (Polynomial.aeval (q • S) p) := by
  have hST : S.comp T = (q⁻¹)⁻¹ • T.comp S := by
    rw [inv_inv, hTS, smul_smul, mul_inv_cancel₀ hq0, one_smul]
  simpa using aeval_comp_eq_of_pseudoComm (q⁻¹) S T hST p

/-- Rescaled flipped polynomial pseudo-commutation when `q ≠ 0`:
`p(q⁻¹ • S) ∘ T = T ∘ p(S)`. -/
theorem aeval_inv_smul_right_comp_eq_of_pseudoComm {q : ℂ} (hq0 : q ≠ 0) (T S : X →L[ℂ] X)
    (hTS : T.comp S = q⁻¹ • S.comp T) (p : Polynomial ℂ) :
    (Polynomial.aeval (q⁻¹ • S) p).comp T = T.comp (Polynomial.aeval S p) := by
  have hST : S.comp T = (q⁻¹)⁻¹ • T.comp S := by
    rw [inv_inv, hTS, smul_smul, mul_inv_cancel₀ hq0, one_smul]
  simpa using aeval_smul_comp_eq_of_pseudoComm (inv_ne_zero hq0) S T hST p

/-- Identification of `leftComplex` as a `pseudoCommutingComplex` with `C = q⁻¹ • T`. -/
theorem leftComplex_eq_pseudoCommutingComplex (q : ℂ) (T S : X →L[ℂ] X)
    (hTS : T.comp S = q⁻¹ • S.comp T)
    (hcomm : T.comp S = S.comp (q⁻¹ • T)) (lam : ℂ) :
    leftComplex q T S hTS lam = pseudoCommutingComplex T S (q⁻¹ • T) hcomm lam := by
  refine BanachComplex.ThreeTermComplex.ext ?_ ?_
  · exact ContinuousLinearMap.ext fun x ↦ by simp
  · exact ContinuousLinearMap.ext fun p ↦ by simp

/-- Identification of `rightComplex` as a `pseudoCommutingComplex` with `C = q • S`. -/
theorem rightComplex_eq_pseudoCommutingComplex (q : ℂ) (T S : X →L[ℂ] X)
    (hTS : T.comp S = q⁻¹ • S.comp T) (hq0 : q ≠ 0)
    (hcomm : S.comp T = T.comp (q • S)) (mu : ℂ) :
    rightComplex q T S hTS hq0 mu = pseudoCommutingComplex S T (q • S) hcomm mu := by
  refine BanachComplex.ThreeTermComplex.ext ?_ ?_
  · exact ContinuousLinearMap.ext fun x ↦ by simp
  · exact ContinuousLinearMap.ext fun p ↦ by simp

/-- Inclusion `σ_l(T, S) ⊆ σ(T) ∪ σ(q⁻¹ • T)`. -/
theorem leftSpectrum_subset_union (q : ℂ) (T S : X →L[ℂ] X)
    (hTS : T.comp S = q⁻¹ • S.comp T) :
    leftSpectrum q T S hTS ⊆ spectrum ℂ T ∪ spectrum ℂ (q⁻¹ • T) := by
  rw [leftSpectrum_eq_pseudoCommutingSpectrum q T S hTS]
  exact pseudoCommutingSpectrum_subset_union T S (q⁻¹ • T) _

/-- Inclusion `σ_r(T, S) ⊆ σ(S) ∪ σ(q • S)`. -/
theorem rightSpectrum_subset_union (q : ℂ) (T S : X →L[ℂ] X)
    (hTS : T.comp S = q⁻¹ • S.comp T) (hq0 : q ≠ 0) :
    rightSpectrum q T S hTS hq0 ⊆ spectrum ℂ S ∪ spectrum ℂ (q • S) := by
  rw [rightSpectrum_eq_pseudoCommutingSpectrum q T S hTS hq0]
  exact pseudoCommutingSpectrum_subset_union S T (q • S) _

end PseudoCommuting

section SliceIsosAndProjection

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℂ X]

/-- Explicit topological complex isomorphism `𝒦((T, S), (λ, 0)) ≃ ℒ_λ(T, S)` implemented by
`(q • 1, -(1 ⊕ 1), 1)`. -/
noncomputable def quantumKoszulComplexLeftIso (q : ℂ) (T S : X →L[ℂ] X)
    (hTS : T.comp S = q⁻¹ • S.comp T) (hq0 : q ≠ 0) (lam : ℂ) :
    BanachComplex.ThreeTermComplexIso
      (quantumKoszulComplex q T S hTS hq0 ⟨(lam, 0), by simp⟩)
      (leftComplex q T S hTS lam) where
  e0 :=
    { toFun := fun x ↦ q • x
      invFun := fun x ↦ q⁻¹ • x
      left_inv := fun x ↦ by dsimp; rw [smul_smul, inv_mul_cancel₀ hq0, one_smul]
      right_inv := fun x ↦ by dsimp; rw [smul_smul, mul_inv_cancel₀ hq0, one_smul]
      map_add' := fun _ _ ↦ smul_add _ _ _
      map_smul' := fun c x ↦ smul_comm q c x
      continuous_toFun := continuous_const.smul continuous_id
      continuous_invFun := continuous_const.smul continuous_id }
  e1 :=
    { toFun := fun p ↦ -p
      invFun := fun p ↦ -p
      left_inv := neg_neg
      right_inv := neg_neg
      map_add' := neg_add
      map_smul' := fun c p ↦ (smul_neg c p).symm
      continuous_toFun := continuous_neg
      continuous_invFun := continuous_neg }
  e2 := ContinuousLinearEquiv.refl ℂ X
  comm0 := ContinuousLinearMap.ext fun x ↦ by
    change -(quantumKoszulComplex q T S hTS hq0 ⟨(lam, 0), by simp⟩).d0 x =
      (leftComplex q T S hTS lam).d0 (q • x)
    refine Prod.ext (by simp) ?_
    simp only [quantumKoszulComplex_d0, Prod.snd_neg, neg_sub, leftComplex_d0, map_smul,
      Prod.smul_snd, smul_sub, smul_smul, mul_inv_cancel₀ hq0, one_smul, mul_comm q lam]
  comm1 := ContinuousLinearMap.ext fun p ↦ by
    change (quantumKoszulComplex q T S hTS hq0 ⟨(lam, 0), by simp⟩).d1 p =
      (leftComplex q T S hTS lam).d1 (-p)
    simp only [quantumKoszulComplex_d1, zero_smul, sub_zero, leftComplex_d1, map_neg]
    abel

/-- Explicit topological complex isomorphism `𝒦((T, S), (0, μ)) ≃ ℛ_μ(T, S)` implemented by
`(1, Prod.swap, -1)`. -/
noncomputable def quantumKoszulComplexRightIso (q : ℂ) (T S : X →L[ℂ] X)
    (hTS : T.comp S = q⁻¹ • S.comp T) (hq0 : q ≠ 0) (mu : ℂ) :
    BanachComplex.ThreeTermComplexIso
      (quantumKoszulComplex q T S hTS hq0 ⟨(0, mu), by simp⟩)
      (rightComplex q T S hTS hq0 mu) where
  e0 := ContinuousLinearEquiv.refl ℂ X
  e1 :=
    { toFun := Prod.swap
      invFun := Prod.swap
      left_inv := Prod.swap_swap
      right_inv := Prod.swap_swap
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_swap
      continuous_invFun := continuous_swap }
  e2 :=
    { toFun := fun x ↦ -x
      invFun := fun x ↦ -x
      left_inv := neg_neg
      right_inv := neg_neg
      map_add' := neg_add
      map_smul' := fun c x ↦ (smul_neg c x).symm
      continuous_toFun := continuous_neg
      continuous_invFun := continuous_neg }
  comm0 := ContinuousLinearMap.ext fun x ↦ by
    change ((quantumKoszulComplex q T S hTS hq0 ⟨(0, mu), by simp⟩).d0 x).swap =
      (rightComplex q T S hTS hq0 mu).d0 x
    refine Prod.ext (by simp) (by simp)
  comm1 := ContinuousLinearMap.ext fun p ↦ by
    change -((quantumKoszulComplex q T S hTS hq0 ⟨(0, mu), by simp⟩).d1 p) =
      (rightComplex q T S hTS hq0 mu).d1 p.swap
    simp only [quantumKoszulComplex_d1, zero_smul, sub_zero, rightComplex_d1, Prod.fst_swap,
      Prod.snd_swap]
    abel

/-- Slice identity `σ_x(T, S) = σ_l(T, S) × {0}`. -/
theorem sigmaX_eq_leftSpectrum_prod (q : ℂ) (T S : X →L[ℂ] X)
    (hTS : T.comp S = q⁻¹ • S.comp T) (hq0 : q ≠ 0) :
    sigmaX q T S hTS hq0 = (fun lam ↦ (lam, (0 : ℂ))) '' leftSpectrum q T S hTS := by
  ext z
  rw [mem_sigmaX_iff, mem_jointSpectrum_iff]
  constructor
  · rintro ⟨⟨hz, hne⟩, hz2⟩
    refine ⟨z.1, ?_, Prod.ext rfl hz2.symm⟩
    rw [mem_leftSpectrum_iff]
    intro hex
    apply hne
    have hiso := quantumKoszulComplexLeftIso q T S hTS hq0 z.1
    have hcx : (⟨(z.1, (0 : ℂ)), by simp⟩ : cxy) = ⟨z, hz⟩ := Subtype.ext (Prod.ext rfl hz2.symm)
    rw [← hcx]
    exact hiso.isExact_iff.mpr hex
  · rintro ⟨lam, hlam, rfl⟩
    rw [mem_leftSpectrum_iff] at hlam
    refine ⟨⟨by simp, fun hex ↦ hlam ?_⟩, rfl⟩
    exact (quantumKoszulComplexLeftIso q T S hTS hq0 lam).isExact_iff.mp hex

/-- Slice identity `σ_y(T, S) = {0} × σ_r(T, S)`. -/
theorem sigmaY_eq_rightSpectrum_prod (q : ℂ) (T S : X →L[ℂ] X)
    (hTS : T.comp S = q⁻¹ • S.comp T) (hq0 : q ≠ 0) :
    sigmaY q T S hTS hq0 = (fun mu ↦ ((0 : ℂ), mu)) '' rightSpectrum q T S hTS hq0 := by
  ext z
  rw [mem_sigmaY_iff, mem_jointSpectrum_iff]
  constructor
  · rintro ⟨⟨hz, hne⟩, hz1⟩
    refine ⟨z.2, ?_, Prod.ext hz1.symm rfl⟩
    rw [mem_rightSpectrum_iff]
    intro hex
    apply hne
    have hiso := quantumKoszulComplexRightIso q T S hTS hq0 z.2
    have hcy : (⟨((0 : ℂ), z.2), by simp⟩ : cxy) = ⟨z, hz⟩ := Subtype.ext (Prod.ext hz1.symm rfl)
    rw [← hcy]
    exact hiso.isExact_iff.mpr hex
  · rintro ⟨mu, hmu, rfl⟩
    rw [mem_rightSpectrum_iff] at hmu
    refine ⟨⟨by simp, fun hex ↦ hmu ?_⟩, rfl⟩
    exact (quantumKoszulComplexRightIso q T S hTS hq0 mu).isExact_iff.mp hex

/-- The $q$-projection property of the joint Taylor spectrum of `(T, S)`:
`σ(T, S) ⊆ ((σ(T) ∪ σ(q⁻¹ • T)) × {0}) ∪ ({0} × (σ(S) ∪ σ(q • S)))`. -/
theorem jointSpectrum_subset_qProjection (q : ℂ) (T S : X →L[ℂ] X)
    (hTS : T.comp S = q⁻¹ • S.comp T) (hq0 : q ≠ 0) :
    jointSpectrum q T S hTS hq0 ⊆
      ((fun lam ↦ (lam, (0 : ℂ))) '' (spectrum ℂ T ∪ spectrum ℂ (q⁻¹ • T))) ∪
        ((fun mu ↦ ((0 : ℂ), mu)) '' (spectrum ℂ S ∪ spectrum ℂ (q • S))) := by
  rw [jointSpectrum_eq_sigmaX_union_sigmaY, sigmaX_eq_leftSpectrum_prod,
    sigmaY_eq_rightSpectrum_prod]
  exact Set.union_subset_union
    (Set.image_mono (leftSpectrum_subset_union q T S hTS))
    (Set.image_mono (rightSpectrum_subset_union q T S hTS hq0))

end SliceIsosAndProjection

section Compactness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private lemma isClosed_pseudoCommutingSpectrum (T S C : X →L[ℂ] X)
    (hcomm : T.comp S = S.comp C) : IsClosed (pseudoCommutingSpectrum T S C hcomm) := by
  have hd0 : (fun lam : ℂ ↦ (pseudoCommutingComplex T S C hcomm lam).d0) =
      fun lam ↦ S.prod (lam • (1 : X →L[ℂ] X) - C) := by
    funext lam
    exact ContinuousLinearMap.ext fun x ↦ Prod.ext (by simp) (by simp)
  have hd1 : (fun lam : ℂ ↦ (pseudoCommutingComplex T S C hcomm lam).d1) =
      fun lam ↦ (lam • (1 : X →L[ℂ] X) - T).comp (.fst ℂ X X) - S.comp (.snd ℂ X X) := by
    funext lam
    exact ContinuousLinearMap.ext fun p ↦ by simp
  rw [pseudoCommutingSpectrum_def]
  refine BanachComplex.isClosed_taylorSpectrum_of_continuous _ ?_ ?_
  · rw [hd0]
    exact (ContinuousLinearMap.prodL ℂ).continuous.comp
      (continuous_const.prodMk ((continuous_id.smul continuous_const).sub continuous_const))
  · rw [hd1]
    exact (((ContinuousLinearMap.compL ℂ (X × X) X X).flip (.fst ℂ X X)).continuous.comp
      ((continuous_id.smul continuous_const).sub continuous_const)).sub continuous_const

/-- The left spectrum `σ_l(T, S)` is compact. -/
theorem isCompact_leftSpectrum (q : ℂ) (T S : X →L[ℂ] X)
    (hTS : T.comp S = q⁻¹ • S.comp T) : IsCompact (leftSpectrum q T S hTS) := by
  rw [leftSpectrum_eq_pseudoCommutingSpectrum q T S hTS]
  exact ((spectrum.isCompact T).union (spectrum.isCompact (q⁻¹ • T))).of_isClosed_subset
    (isClosed_pseudoCommutingSpectrum T S (q⁻¹ • T) _)
    (pseudoCommutingSpectrum_subset_union T S (q⁻¹ • T) _)

/-- The right spectrum `σ_r(T, S)` is compact. -/
theorem isCompact_rightSpectrum (q : ℂ) (T S : X →L[ℂ] X)
    (hTS : T.comp S = q⁻¹ • S.comp T) (hq0 : q ≠ 0) :
    IsCompact (rightSpectrum q T S hTS hq0) := by
  rw [rightSpectrum_eq_pseudoCommutingSpectrum q T S hTS hq0]
  exact ((spectrum.isCompact S).union (spectrum.isCompact (q • S))).of_isClosed_subset
    (isClosed_pseudoCommutingSpectrum S T (q • S) _)
    (pseudoCommutingSpectrum_subset_union S T (q • S) _)

/-- The horizontal spectral slice `σ_x(T, S)` is compact. -/
theorem isCompact_sigmaX (q : ℂ) (T S : X →L[ℂ] X)
    (hTS : T.comp S = q⁻¹ • S.comp T) (hq0 : q ≠ 0) :
    IsCompact (sigmaX q T S hTS hq0) := by
  rw [sigmaX_eq_leftSpectrum_prod]
  exact (isCompact_leftSpectrum q T S hTS).image (continuous_id.prodMk continuous_const)

/-- The vertical spectral slice `σ_y(T, S)` is compact. -/
theorem isCompact_sigmaY (q : ℂ) (T S : X →L[ℂ] X)
    (hTS : T.comp S = q⁻¹ • S.comp T) (hq0 : q ≠ 0) :
    IsCompact (sigmaY q T S hTS hq0) := by
  rw [sigmaY_eq_rightSpectrum_prod]
  exact (isCompact_rightSpectrum q T S hTS hq0).image (continuous_const.prodMk continuous_id)

/-- The joint Taylor spectrum `σ(T, S)` is compact. -/
theorem isCompact_jointSpectrum (q : ℂ) (T S : X →L[ℂ] X)
    (hTS : T.comp S = q⁻¹ • S.comp T) (hq0 : q ≠ 0) :
    IsCompact (jointSpectrum q T S hTS hq0) := by
  rw [jointSpectrum_eq_sigmaX_union_sigmaY]
  exact (isCompact_sigmaX q T S hTS hq0).union (isCompact_sigmaY q T S hTS hq0)

end Compactness

section NonEmptinessAndRemark

private lemma nontrivial_clm_of_nontrivial (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Nontrivial E] : Nontrivial (E →L[ℂ] E) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact ⟨⟨1, 0, fun h ↦ hx (by simpa using DFunLike.congr_fun h x)⟩⟩

private lemma frontier_spectrum_nonempty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [Nontrivial E] (B : E →L[ℂ] E) :
    (frontier (spectrum ℂ B)).Nonempty := by
  have _ : Nontrivial (E →L[ℂ] E) := nontrivial_clm_of_nontrivial E
  obtain ⟨μ, hμ, hmax⟩ := (spectrum.isCompact B).exists_isMaxOn (spectrum.nonempty B)
    continuous_norm.continuousOn
  rw [frontier_eq_closure_inter_closure]
  refine ⟨μ, subset_closure hμ, Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
  by_cases hμ0 : μ = 0
  · subst hμ0
    refine ⟨((ε / 2 : ℝ) : ℂ), ?_, ?_⟩
    · intro hz
      have hle : ‖((ε / 2 : ℝ) : ℂ)‖ ≤ ‖(0 : ℂ)‖ := hmax hz
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε), norm_zero] at hle
      linarith
    · rw [dist_zero_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
  · have hμpos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ0
    let r : ℝ := ε / (2 * ‖μ‖)
    refine ⟨((1 + r : ℝ) : ℂ) • μ, ?_, ?_⟩
    · intro hz
      have hle : ‖((1 + r : ℝ) : ℂ) • μ‖ ≤ ‖μ‖ := hmax hz
      rw [smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)] at hle
      have hrpos : 0 < r := by positivity
      nlinarith
    · rw [dist_comm, dist_eq_norm, smul_eq_mul, ← sub_one_mul]
      have hr1 : ((1 + r : ℝ) : ℂ) - 1 = (r : ℂ) := by push_cast; ring
      rw [hr1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hcalc : r * ‖μ‖ = ε / 2 := by dsimp [r]; field_simp
      rw [hcalc]
      exact half_lt_self hε

private lemma not_isExact_of_unit_tendsto_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (K : BanachComplex.ThreeTermComplex ℂ E (E × E) E)
    (ξ : ℕ → E) (hnorm : ∀ n, ‖ξ n‖ = 1) (htend : Tendsto (fun n ↦ K.d0 (ξ n)) atTop (𝓝 0)) :
    ¬ K.IsExact := by
  intro hex
  have hinj : Function.Injective K.d0 := (BanachComplex.ThreeTermComplex.isExact_def K).mp hex |>.1
  have hrng : LinearMap.range K.d0.toLinearMap = LinearMap.ker K.d1.toLinearMap :=
    (BanachComplex.ThreeTermComplex.isExact_def K).mp hex |>.2.1
  have hclosed : IsClosed (Set.range K.d0) := by
    change IsClosed (LinearMap.range K.d0.toLinearMap : Set (E × E))
    rw [hrng]
    exact K.d1.isClosed_ker
  obtain ⟨C, hC⟩ := K.d0.antilipschitz_of_injective_of_isClosed_range hinj hclosed
  have hbound : ∀ n, (1 : ℝ) ≤ (C : ℝ) * ‖K.d0 (ξ n)‖ := fun n ↦ by
    have h := hC.le_mul_dist (ξ n) 0
    simpa [dist_zero_right, hnorm n] using h
  have hzero : Tendsto (fun n ↦ (C : ℝ) * ‖K.d0 (ξ n)‖) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul htend.norm
  have hcontra : (1 : ℝ) ≤ 0 := ge_of_tendsto hzero (Eventually.of_forall hbound)
  norm_num at hcontra

private lemma pseudoCommutingSpectrum_nonempty_of_zero_mem_spectrum {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (A B C : X →L[ℂ] X)
    (hcomm : A.comp B = B.comp C) (h0 : (0 : ℂ) ∈ spectrum ℂ B) :
    (pseudoCommutingSpectrum A B C hcomm).Nonempty := by
  let Y := LinearMap.ker B.toLinearMap
  have hC_inv : ∀ y ∈ Y, C y ∈ Y := fun y hy ↦ by
    change B (C y) = 0
    have hcomp := DFunLike.congr_fun hcomm y
    simp only [ContinuousLinearMap.comp_apply] at hcomp
    rw [← hcomp, show B y = 0 from hy, map_zero]
  by_cases hker : Nontrivial Y
  · have : CompleteSpace Y := B.isClosed_ker.completeSpace_coe
    let C₀ : Y →L[ℂ] Y := (C.comp Y.subtypeL).codRestrict Y fun y ↦ hC_inv y.1 y.2
    obtain ⟨ω, hω⟩ := frontier_spectrum_nonempty C₀
    obtain ⟨ζ, hζ_norm, hζ_lim⟩ :=
      (ContinuousLinearMap.mem_approximatePointSpectrum_iff C₀ ω).mp
        (ContinuousLinearMap.frontier_spectrum_subset_approximatePointSpectrum C₀ hω)
    have hlimY : Tendsto (fun n ↦ ((C₀ (ζ n) - ω • ζ n : Y) : X)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Submodule.coe_subtypeL, Submodule.coe_subtype, map_zero] using
        (Submodule.subtypeL Y).continuous.tendsto 0 |>.comp hζ_lim
    have hlim_d0 : Tendsto (fun n ↦ (pseudoCommutingComplex A B C hcomm ω).d0 (ζ n : X))
        atTop (𝓝 (0 : X × X)) := by
      have hd0 : (fun n ↦ (pseudoCommutingComplex A B C hcomm ω).d0 (ζ n : X)) =
          fun n ↦ ((0 : X), -((C₀ (ζ n) - ω • ζ n : Y) : X)) := by
        funext n
        rw [pseudoCommutingComplex_d0]
        refine Prod.ext (ζ n).2 ?_
        have hC0 : ((C₀ (ζ n) : Y) : X) = C (ζ n : X) := rfl
        rw [Submodule.coe_sub, Submodule.coe_smul_of_tower, hC0, neg_sub]
      rw [hd0, show (0 : X × X) = ((0 : X), -(0 : X)) from Prod.ext rfl neg_zero.symm, nhds_prod_eq]
      exact tendsto_const_nhds.prodMk hlimY.neg
    refine ⟨ω, ?_⟩
    rw [mem_pseudoCommutingSpectrum_iff]
    exact not_isExact_of_unit_tendsto_zero (pseudoCommutingComplex A B C hcomm ω)
      (fun n ↦ (ζ n : X)) (fun n ↦ by simpa using hζ_norm n) hlim_d0
  · rw [not_nontrivial_iff_subsingleton] at hker
    have hinj : Function.Injective B :=
      (injective_iff_map_eq_zero B).mpr fun x hx ↦
        congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : Y) 0)
    have hnot : ¬ Function.Surjective B := fun hsurj ↦
      (spectrum.zero_mem_iff ℂ).mp h0
        (ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hinj, hsurj⟩)
    obtain ⟨ω, -, hnot_top⟩ :=
      BanachComplex.exists_mem_spectrum_not_surjective_add B C A hcomm.symm hnot
    refine ⟨ω, ?_⟩
    rw [mem_pseudoCommutingSpectrum_iff]
    intro hex
    have hsurj : Function.Surjective (pseudoCommutingComplex A B C hcomm ω).d1 :=
      (BanachComplex.ThreeTermComplex.isExact_def _).mp hex |>.2.2
    apply hnot_top
    rw [eq_top_iff]
    intro y _
    obtain ⟨⟨u, v⟩, huv⟩ := hsurj y
    rw [pseudoCommutingComplex_d1] at huv
    have heq : y = B (-v) + (ω • (1 : X →L[ℂ] X) - A) u := by
      rw [map_neg, sub_apply, smul_apply, one_apply_eq_self, ← huv]
      abel
    rw [heq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨-v, rfl⟩) (Submodule.mem_sup_right ⟨u, rfl⟩)

/-- Nonzero elements of `σ(T * S)` coincide with nonzero elements of `σ(S * T)`. -/
theorem spectrum_mul_comm_sdiff_zero {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] (T S : X →L[ℂ] X) :
    spectrum ℂ (T * S) \ {0} = spectrum ℂ (S * T) \ {0} :=
  spectrum.nonzero_mul_comm T S

private lemma spectrum_mul_eq_singleton_zero_of_norm_ne_one {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X] (q : ℂ) (T S : X →L[ℂ] X)
    (hTS : T.comp S = q⁻¹ • S.comp T) (hq0 : q ≠ 0) (hqnorm : ‖q‖ ≠ 1) :
    spectrum ℂ (T * S) = {0} := by
  have _ : Nontrivial (X →L[ℂ] X) := nontrivial_clm_of_nontrivial X
  have hST : S * T = q • (T * S) := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, hTS, smul_smul,
      mul_inv_cancel₀ hq0, one_smul]
  have hspec : spectrum ℂ (S * T) = q • spectrum ℂ (T * S) := by
    rw [hST]
    exact spectrum.unit_smul_eq_smul (T * S) (Units.mk0 q hq0)
  have hsub : spectrum ℂ (T * S) ⊆ {0} := by
    intro z hz
    by_contra hz0
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hbd : ∀ w ∈ spectrum ℂ (T * S), ‖w‖ ≤ ‖T * S‖ * ‖(1 : X →L[ℂ] X)‖ :=
      fun _ hw ↦ spectrum.norm_le_norm_mul_of_mem hw
    rcases lt_or_gt_of_ne hqnorm with hqlt | hqgt
    · have hinvgt : 1 < ‖q⁻¹‖ := by
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.mpr hq0)).mpr hqlt
      have hpow : ∀ n : ℕ, (q⁻¹) ^ n * z ∈ spectrum ℂ (T * S) ∧ (q⁻¹) ^ n * z ≠ 0 := by
        intro n
        induction n with
        | zero => simpa using ⟨hz, hz0⟩
        | succ n ih =>
            rcases ih with ⟨hw, hw0⟩
            have hdiff : q⁻¹ ^ n * z ∈ spectrum ℂ (T * S) \ {0} := ⟨hw, hw0⟩
            rw [spectrum_mul_comm_sdiff_zero T S] at hdiff
            have hwST : q⁻¹ ^ n * z ∈ spectrum ℂ (S * T) := hdiff.1
            rw [hspec] at hwST
            rcases Set.mem_smul_set.mp hwST with ⟨u, hu, huq⟩
            have hueq : u = q⁻¹ * (q⁻¹ ^ n * z) := by
              rw [← huq, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]
            refine ⟨?_, mul_ne_zero (pow_ne_zero (n + 1) (inv_ne_zero hq0)) hz0⟩
            rwa [pow_succ', mul_assoc, ← hueq]
      have htend : Tendsto (fun n : ℕ ↦ ‖(q⁻¹) ^ n * z‖) atTop atTop := by
        simpa [norm_mul, norm_pow] using
          (tendsto_pow_atTop_atTop_of_one_lt hinvgt).atTop_mul_const hzpos
      obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop (‖T * S‖ * ‖(1 : X →L[ℂ] X)‖)).exists
      linarith [hbd _ (hpow n).1]
    · have hpow : ∀ n : ℕ, q ^ n * z ∈ spectrum ℂ (T * S) ∧ q ^ n * z ≠ 0 := by
        intro n
        induction n with
        | zero => simpa using ⟨hz, hz0⟩
        | succ n ih =>
            rcases ih with ⟨hw, hw0⟩
            have hqw : q * (q ^ n * z) ∈ spectrum ℂ (S * T) := by
              rw [hspec]
              exact Set.smul_mem_smul_set hw
            have hqw0 : q * (q ^ n * z) ≠ 0 := mul_ne_zero hq0 hw0
            have hdiff : q * (q ^ n * z) ∈ spectrum ℂ (S * T) \ {0} := ⟨hqw, hqw0⟩
            rw [← spectrum_mul_comm_sdiff_zero T S] at hdiff
            refine ⟨?_, mul_ne_zero (pow_ne_zero (n + 1) hq0) hz0⟩
            rw [pow_succ', mul_assoc]
            exact hdiff.1
      have htend : Tendsto (fun n : ℕ ↦ ‖q ^ n * z‖) atTop atTop := by
        simpa [norm_mul, norm_pow] using
          (tendsto_pow_atTop_atTop_of_one_lt hqgt).atTop_mul_const hzpos
      obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop (‖T * S‖ * ‖(1 : X →L[ℂ] X)‖)).exists
      linarith [hbd _ (hpow n).1]
  exact Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨spectrum.nonempty (T * S), fun _ hz ↦ hsub hz⟩

/-- If `T` and `S` are invertible with `T ∘ S = q⁻¹ • S ∘ T` on a nontrivial Banach space, then
`σ(T, S) = ∅` and `‖q‖ = 1`. -/
theorem norm_eq_one_and_jointSpectrum_eq_empty_of_isUnit {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X] (q : ℂ) (T S : X →L[ℂ] X)
    (hTS : T.comp S = q⁻¹ • S.comp T) (hq0 : q ≠ 0) (hT : IsUnit T) (hS : IsUnit S) :
    jointSpectrum q T S hTS hq0 = ∅ ∧ ‖q‖ = 1 := by
  have hL : leftSpectrum q T S hTS = ∅ := by
    rw [leftSpectrum_eq_pseudoCommutingSpectrum q T S hTS]
    exact pseudoCommutingSpectrum_eq_empty_of_isUnit T S (q⁻¹ • T) _ hS
  have hR : rightSpectrum q T S hTS hq0 = ∅ := by
    rw [rightSpectrum_eq_pseudoCommutingSpectrum q T S hTS hq0]
    exact pseudoCommutingSpectrum_eq_empty_of_isUnit S T (q • S) _ hT
  have hemp : jointSpectrum q T S hTS hq0 = ∅ := by
    rw [jointSpectrum_eq_sigmaX_union_sigmaY, sigmaX_eq_leftSpectrum_prod,
      sigmaY_eq_rightSpectrum_prod, hL, hR, Set.image_empty, Set.image_empty, Set.empty_union]
  refine ⟨hemp, ?_⟩
  by_contra hqnorm
  have hspec := spectrum_mul_eq_singleton_zero_of_norm_ne_one q T S hTS hq0 hqnorm
  have h0 : (0 : ℂ) ∈ spectrum ℂ (T * S) := by rw [hspec]; exact rfl
  exact (spectrum.zero_mem_iff ℂ).mp h0 (hT.mul hS)

/-- Remark 4.1 (first part): if `0 ∈ σ(T)`, then `σ_y(T, S)` is nonempty. -/
theorem sigmaY_nonempty_of_zero_mem_spectrum {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (q : ℂ) (T S : X →L[ℂ] X)
    (hTS : T.comp S = q⁻¹ • S.comp T) (hq0 : q ≠ 0) (h0 : (0 : ℂ) ∈ spectrum ℂ T) :
    (sigmaY q T S hTS hq0).Nonempty := by
  have hne : (rightSpectrum q T S hTS hq0).Nonempty := by
    rw [rightSpectrum_eq_pseudoCommutingSpectrum q T S hTS hq0]
    exact pseudoCommutingSpectrum_nonempty_of_zero_mem_spectrum S T (q • S) _ h0
  rw [sigmaY_eq_rightSpectrum_prod]
  exact hne.image _

/-- Remark 4.1 (second part): if `0 ∈ σ(S)`, then `σ_x(T, S)` is nonempty. -/
theorem sigmaX_nonempty_of_zero_mem_spectrum {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (q : ℂ) (T S : X →L[ℂ] X)
    (hTS : T.comp S = q⁻¹ • S.comp T) (hq0 : q ≠ 0) (h0 : (0 : ℂ) ∈ spectrum ℂ S) :
    (sigmaX q T S hTS hq0).Nonempty := by
  have hne : (leftSpectrum q T S hTS).Nonempty := by
    rw [leftSpectrum_eq_pseudoCommutingSpectrum q T S hTS]
    exact pseudoCommutingSpectrum_nonempty_of_zero_mem_spectrum T S (q⁻¹ • T) _ h0
  rw [sigmaX_eq_leftSpectrum_prod]
  exact hne.image _

/-- Non-emptiness and compactness of the joint Taylor spectrum when `‖q‖ ≠ 1`. -/
theorem proposition_propNVs {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [Nontrivial X] (q : ℂ) (T S : X →L[ℂ] X)
    (hTS : T.comp S = q⁻¹ • S.comp T) (hq0 : q ≠ 0) (hqnorm : ‖q‖ ≠ 1) :
    (jointSpectrum q T S hTS hq0).Nonempty ∧ IsCompact (jointSpectrum q T S hTS hq0) := by
  refine ⟨?_, isCompact_jointSpectrum q T S hTS hq0⟩
  have hspec := spectrum_mul_eq_singleton_zero_of_norm_ne_one q T S hTS hq0 hqnorm
  have h0mul : (0 : ℂ) ∈ spectrum ℂ (T * S) := by rw [hspec]; exact rfl
  have hnot_unit : ¬ IsUnit (T * S) := (spectrum.zero_mem_iff ℂ).mp h0mul
  have hzero : (0 : ℂ) ∈ spectrum ℂ T ∨ (0 : ℂ) ∈ spectrum ℂ S := by
    by_contra h
    simp only [not_or, spectrum.zero_notMem_iff] at h
    exact hnot_unit (h.1.mul h.2)
  rw [jointSpectrum_eq_sigmaX_union_sigmaY]
  rcases hzero with hT0 | hS0
  · exact (sigmaY_nonempty_of_zero_mem_spectrum q T S hTS hq0 hT0).mono Set.subset_union_right
  · exact (sigmaX_nonempty_of_zero_mem_spectrum q T S hTS hq0 hS0).mono Set.subset_union_left

end NonEmptinessAndRemark

end Papers.arxiv_2412_04824
