module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy E. Faver, Hermen Jan Hupkes, J.
   Douglas Wright, "Small-amplitude periodic traveling waves in dimer Fermi-Pasta-Ulam-Tsingou
   lattices", arXiv:2412.17733, https://arxiv.org/abs/2412.17733v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17733.Symmetry

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Reflection, Flip, Mass-Dimer, and Spring-Dimer Symmetries

This module formalizes under standard Lean axioms the spatial reflection `R` (`lem: R`), the
component-swap involution `J` (`eqn: J`), the concrete mass-dimer symmetry `S_M = -R` (`κ = 1`),
the concrete spring-dimer symmetry `S_K = -R J` (`m = 1`), the shift-symmetry identity
(`lem: sd`), and the spring-dimer kernel-parity characterization (`lem: sd nub sym`) of
`arXiv:2412.17733v1` (Section 5.3 and Appendix B.6).

## Main declarations

* `Papers.arxiv_2412_17733.lem_R`: derivative anticommutation, shift conjugation, and
  self-adjointness of `pairReflect`.
* `Papers.arxiv_2412_17733.flipOp`: isometric component-swap operator `J(φ₁, φ₂) = (φ₂, φ₁)`.
* `Papers.arxiv_2412_17733.massDimerSym`, `massDimerSym_nub1`, `massDimerSym_nub2`: concrete
  `DimerSymmetry` for mass dimers (`V₁ = V₂`, `κ = 1`) and corrected eigenvector parities.
* `Papers.arxiv_2412_17733.springDimerSym`, `springDimerSym_pairShift`, `lem_sd_nub_sym`:
  concrete `DimerSymmetry` for spring dimers (`m = 1`), shift commutation, and `ω_c = j π` parity
  characterization.

## Formalization Notes

* Fixes the mass-dimer signs (`S_M ν₁^c = -ν₁^c`, `S_M ν₂^c = ν₂^c`, so `ν_+^c = ν₂^c` and
  `ν_-^c = ν₁^c`) and resolves the two canceling sign slips in the Appendix B.6 proof of
  `lem_sd_nub_sym`.
-/

public section

noncomputable section

open Complex Real Sobolev TauCeti
open scoped InnerProductSpace Sobolev.CircleRealSobolev

namespace Papers.arxiv_2412_17733

/-! ### Section 5.3 and Appendix B.6: Reflection, flip, mass dimer, and spring dimer symmetries -/

section ConcreteSymmetries

/-- Properties of the spatial reflection operator `R φ(x) = φ(-x)` (`lem: R`). -/
theorem lem_R :
    (∀ φ : SobolevPair 2,
      pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) (pairReflect φ) =
        -(pairReflect (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) φ))) ∧
    (∀ (s : ℝ) (θ : ℝ) (φ : SobolevPair s),
      pairReflect (pairShift θ φ) = pairShift (-θ) (pairReflect φ)) ∧
    (∀ (s : ℝ) (φ η : SobolevPair s),
      inner ℝ (pairReflect η) (pairReflect φ) = inner ℝ φ η) := by
  refine ⟨fun φ ↦ ext_coeffPair fun n ↦ ?_, fun s θ φ ↦ ?_, fun s φ η ↦ ?_⟩
  · ext i; fin_cases i <;>
    · simp only [coeffPair_pairDeriv, coeffPair_pairReflect, coeffPair_neg_apply,
        Int.cast_neg, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  · rw [pairShift_pairReflect, neg_neg]
  · rw [inner_pairReflect, real_inner_comm]

/-- Component-swap ("flip") linear isometric equivalence `J(φ₁, φ₂) = (φ₂, φ₁)` on
`SobolevPair s` (`eqn: J`). -/
def flipOp {s : ℝ} : SobolevPair s ≃ₗᵢ[ℝ] SobolevPair s where
  toFun φ := WithLp.toLp 2 (φ.snd, φ.fst)
  invFun φ := WithLp.toLp 2 (φ.snd, φ.fst)
  left_inv φ := by refine WithLp.ofLp_injective 2 ?_; rfl
  right_inv φ := by refine WithLp.ofLp_injective 2 ?_; rfl
  map_add' _ _ := by refine WithLp.ofLp_injective 2 ?_; rfl
  map_smul' _ _ := by refine WithLp.ofLp_injective 2 ?_; rfl
  norm_map' φ := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    simp [WithLp.prod_norm_sq_eq_of_L2, add_comm]

@[simp]
theorem flipOp_fst {s : ℝ} (φ : SobolevPair s) : (flipOp φ).fst = φ.snd := by rfl

@[simp]
theorem flipOp_snd {s : ℝ} (φ : SobolevPair s) : (flipOp φ).snd = φ.fst := by rfl

@[simp]
theorem flipOp_flipOp {s : ℝ} (φ : SobolevPair s) : flipOp (flipOp φ) = φ := by
  refine WithLp.ofLp_injective 2 ?_; rfl

theorem coeffPair_flipOp_zero {s : ℝ} (φ : SobolevPair s) (n : ℤ) :
    coeffPair (flipOp φ) n 0 = coeffPair φ n 1 := by rfl

theorem coeffPair_flipOp_one {s : ℝ} (φ : SobolevPair s) (n : ℤ) :
    coeffPair (flipOp φ) n 1 = coeffPair φ n 0 := by rfl

@[simp]
theorem pairInclusion_flipOp {r s : ℝ} (h : r ≤ s) (φ : SobolevPair s) :
    pairInclusion h (flipOp φ) = flipOp (pairInclusion h φ) := by
  refine WithLp.ofLp_injective 2 ?_; rfl

@[simp]
theorem pairDeriv_flipOp {r s : ℝ} (h : r + 1 ≤ s) (φ : SobolevPair s) :
    pairDeriv h (flipOp φ) = flipOp (pairDeriv h φ) := by
  refine WithLp.ofLp_injective 2 ?_; rfl

@[simp]
theorem pairReflect_flipOp {s : ℝ} (φ : SobolevPair s) :
    pairReflect (flipOp φ) = flipOp (pairReflect φ) := by
  refine WithLp.ofLp_injective 2 ?_; rfl

@[simp]
theorem pairShift_flipOp {s : ℝ} (θ : ℝ) (φ : SobolevPair s) :
    pairShift θ (flipOp φ) = flipOp (pairShift θ φ) := by
  refine WithLp.ofLp_injective 2 ?_; rfl

@[simp]
theorem flipOp_oneb {s : ℝ} : flipOp (oneb (s := s)) = oneb := by
  refine WithLp.ofLp_injective 2 ?_
  ext1 <;> simp [oneb_def]

private theorem pairReflect_oneb {s : ℝ} : pairReflect (oneb (s := s)) = oneb := by
  refine WithLp.ofLp_injective 2 ?_
  ext1 <;> simp [oneb_def, pairReflect_apply, CircleRealSobolev.reflect_constMode]

private theorem potentialMap_pairReflect {s : ℝ} (hs : 1 / 2 < s) (V₁ V₂ : ℝ → ℝ)
    (p : SobolevPair s) :
    potentialMap hs V₁ V₂ (pairReflect p) = pairReflect (potentialMap hs V₁ V₂ p) := by
  refine WithLp.ofLp_injective 2 ?_
  ext1 <;> simp [pairReflect_apply, CircleRealSobolev.reflect_nemytskii]

private theorem potentialMap_flipOp {s : ℝ} (hs : 1 / 2 < s) (V : ℝ → ℝ) (p : SobolevPair s) :
    potentialMap hs V V (flipOp p) = flipOp (potentialMap hs V V p) := by
  refine WithLp.ofLp_injective 2 ?_
  ext1 <;> simp [potentialMap_fst, potentialMap_snd]

private theorem DeltaPlus_neg_pairReflect {s : ℝ} (ω : ℝ) (φ : SobolevPair s) :
    DeltaPlus ω (-pairReflect φ) = pairReflect (flipOp (DeltaPlus ω φ)) := by
  refine WithLp.ofLp_injective 2 ?_
  ext1
  · simp [pairReflect_apply, CircleRealSobolev.shift_reflect]
    abel
  · simp [pairReflect_apply, CircleRealSobolev.shift_reflect]
    abel

private theorem pairInclusion_pairReflect {r s : ℝ} (h : r ≤ s) (p : SobolevPair s) :
    pairInclusion h (pairReflect p) = pairReflect (pairInclusion h p) :=
  ext_coeffPair fun n ↦ by simp

/-- Concrete mass-dimer symmetry `S_M φ = -R φ` (`V₁ = V₂ = V`, `κ = 1`). -/
def massDimerSym (V : ℝ → ℝ) (m : ℝ) : DimerSymmetry V V m where
  op0 := -(pairReflect (s := 0)).toLinearIsometry.toContinuousLinearMap
  op2 := -(pairReflect (s := 2)).toLinearIsometry.toContinuousLinearMap
  incl_op2 φ := by
    refine WithLp.ofLp_injective 2 ?_
    ext1 <;> simp [pairReflect_apply, pairInclusion_apply, CircleRealSobolev.inclusion_reflect]
  G_invar c ω φ := by
    rw [actionFunctionalG_def, actionFunctionalG_def,
      kineticEnergyT_def, potentialEnergyP_def, kineticEnergyT_def, potentialEnergyP_def]
    have hkin : inner ℝ (mulMassMatrix m (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2)
          (-pairReflect φ))) (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (-pairReflect φ)) =
        inner ℝ (mulMassMatrix m (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2) φ))
          (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) φ) := by
      have h2nd : pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2) (-pairReflect φ) =
          -pairReflect (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2) φ) := by
        apply ext_coeffPair; intro n; ext i
        simp only [coeffPair_pairSecondDeriv, coeffPair_neg_apply, coeffPair_pairReflect,
          PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Int.cast_neg, neg_sq]
        ring
      have hmul : mulMassMatrix m
            (-pairReflect (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2) φ)) =
          -pairReflect (mulMassMatrix m (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2) φ)) := by
        refine WithLp.ofLp_injective 2 ?_; ext1 <;> simp [pairReflect_apply]
      rw [h2nd, hmul, map_neg, pairInclusion_pairReflect, inner_neg_left, inner_neg_right,
        neg_neg, inner_pairReflect]
    have hpot : inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2)
          (potentialMap (by norm_num : (1 / 2 : ℝ) < 2) V V (DeltaPlus ω (-pairReflect φ))))
          oneb =
        inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2)
          (potentialMap (by norm_num : (1 / 2 : ℝ) < 2) V V (DeltaPlus ω φ))) oneb := by
      rw [DeltaPlus_neg_pairReflect, potentialMap_pairReflect, potentialMap_flipOp,
        pairInclusion_pairReflect, pairInclusion_flipOp]
      calc inner ℝ (pairReflect (flipOp _)) (oneb (s := 0))
          = inner ℝ (pairReflect (flipOp _)) (pairReflect (oneb (s := 0))) := by
              rw [pairReflect_oneb]
        _ = inner ℝ (flipOp _) (oneb (s := 0)) := inner_pairReflect _ _
        _ = inner ℝ (flipOp _) (flipOp (oneb (s := 0))) := by rw [flipOp_oneb]
        _ = inner ℝ _ (oneb (s := 0)) := flipOp.inner_map_map _ _
    simp only [neg_apply, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometry.coe_toContinuousLinearMap] at hkin hpot ⊢
    rw [hkin, hpot]
  involution φ := by simp
  selfAdjoint φ η := by
    simp only [neg_apply, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometry.coe_toContinuousLinearMap, inner_neg_left, inner_neg_right,
      inner_pairReflect_left]
  anticomm_deriv φ := by
    simp only [neg_apply, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometry.coe_toContinuousLinearMap, map_neg]
    rw [lem_R.1 φ, neg_neg]

@[simp]
theorem massDimerSym_op2_apply (V : ℝ → ℝ) (m : ℝ) (φ : SobolevPair 2) :
    (massDimerSym V m).op2 φ = -pairReflect φ := by rfl

@[simp]
theorem massDimerSym_op0_apply (V : ℝ → ℝ) (m : ℝ) (φ : SobolevPair 0) :
    (massDimerSym V m).op0 φ = -pairReflect φ := by rfl

/-- Mass-dimer action on the oscillatory kernel eigenfunctions (`κ = 1`):
`S_M ν₁^c = -ν₁^c` and `S_M ν₂^c = ν₂^c` (so `ν_+^c = ν₂^c` and `ν_-^c = ν₁^c`). -/
theorem massDimerSym_nub1 (V : ℝ → ℝ) (m c : ℝ) :
    (massDimerSym V m).op2 (nub1 (s := 2) 1 m c) = -(nub1 (s := 2) 1 m c) := by
  have hreal0 : (muVec 1 c (criticalFreq 1 m c) 0).im = 0 := by
    rw [muVec_zero]
    have hcos : Complex.exp (I * ↑(criticalFreq 1 m c)) +
        (1 : ℂ) * Complex.exp (-I * ↑(criticalFreq 1 m c)) =
        ((2 * Real.cos (criticalFreq 1 m c) : ℝ) : ℂ) := by
      rw [one_mul, mul_comm I (criticalFreq 1 m c : ℂ), show -I * (criticalFreq 1 m c : ℂ) =
        ((-(criticalFreq 1 m c) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
        Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
      push_cast; ring
    simp only [Complex.ofReal_one] at hcos ⊢
    rw [hcos, Complex.ofReal_im]
  have hreal1 : (muVec 1 c (criticalFreq 1 m c) 1).im = 0 := by
    rw [muVec_one, Complex.ofReal_im]
  apply ext_coeffPair; intro n
  rcases eq_or_ne n 1 with rfl | h1
  · ext i
    simp only [massDimerSym_op2_apply, coeffPair_neg_apply, coeffPair_pairReflect, nub1_def,
      coeffPair_pairRealMode_neg one_ne_zero, coeffPair_pairRealMode_self one_ne_zero,
      PiLp.neg_apply]
    fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, star_div₀, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_eq_iff_im.2 hreal0, Complex.conj_eq_iff_im.2 hreal1]
  · rcases eq_or_ne n (-1) with rfl | h2
    · ext i
      simp only [massDimerSym_op2_apply, coeffPair_neg_apply, coeffPair_pairReflect, neg_neg,
        nub1_def, coeffPair_pairRealMode_self one_ne_zero,
        coeffPair_pairRealMode_neg one_ne_zero, PiLp.neg_apply]
      fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, star_div₀, Complex.star_def, Complex.conj_ofReal,
          Complex.conj_eq_iff_im.2 hreal0, Complex.conj_eq_iff_im.2 hreal1]
    · have h1' : -n ≠ 1 := by omega
      have h2' : -n ≠ -1 := by omega
      simp [massDimerSym_op2_apply, nub1_def, coeffPair_pairRealMode_of_ne h1 h2,
        coeffPair_pairRealMode_of_ne h1' h2']

theorem massDimerSym_nub2 (V : ℝ → ℝ) (m c : ℝ) :
    (massDimerSym V m).op2 (nub2 (s := 2) 1 m c) = nub2 (s := 2) 1 m c := by
  have h := (lem_Scal_nub_iff (massDimerSym V m) 1 c (-1)).1 (by
    simpa using massDimerSym_nub1 V m c)
  simpa using h

/-- Concrete spring-dimer symmetry `S_K φ = -R (J φ)` (`m = 1`). -/
def springDimerSym (V₁ V₂ : ℝ → ℝ) : DimerSymmetry V₁ V₂ 1 where
  op0 := -(pairReflect (s := 0)).toLinearIsometry.toContinuousLinearMap.comp
    (flipOp (s := 0)).toLinearIsometry.toContinuousLinearMap
  op2 := -(pairReflect (s := 2)).toLinearIsometry.toContinuousLinearMap.comp
    (flipOp (s := 2)).toLinearIsometry.toContinuousLinearMap
  incl_op2 φ := by
    refine WithLp.ofLp_injective 2 ?_
    ext1 <;> simp [pairReflect_apply, pairInclusion_apply, CircleRealSobolev.inclusion_reflect]
  G_invar c ω φ := by
    rw [actionFunctionalG_def, actionFunctionalG_def,
      kineticEnergyT_def, potentialEnergyP_def, kineticEnergyT_def, potentialEnergyP_def]
    have hkin : inner ℝ (mulMassMatrix 1 (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2)
          (-pairReflect (flipOp φ))))
          (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (-pairReflect (flipOp φ))) =
        inner ℝ (mulMassMatrix 1 (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2) φ))
          (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) φ) := by
      have hm1 : ∀ ψ : SobolevPair 0, mulMassMatrix 1 ψ = ψ := fun ψ ↦
        WithLp.ofLp_injective 2 (by ext1 <;> simp)
      have h2nd : pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2) (-pairReflect (flipOp φ)) =
          -pairReflect (flipOp (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2) φ)) := by
        apply ext_coeffPair; intro n; ext i
        fin_cases i <;>
        · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, coeffPair_pairSecondDeriv,
            coeffPair_neg_apply, coeffPair_pairReflect, coeffPair_flipOp_zero,
            coeffPair_flipOp_one, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
            Int.cast_neg, neg_sq]
          ring
      have hinc : pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (-pairReflect (flipOp φ)) =
          -pairReflect (flipOp (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) φ)) := by
        rw [map_neg, pairInclusion_pairReflect, pairInclusion_flipOp]
      rw [hm1, hm1, h2nd, hinc, inner_neg_left, inner_neg_right, neg_neg, inner_pairReflect,
        flipOp.inner_map_map]
    have hdp : DeltaPlus ω (-pairReflect (flipOp φ)) =
        WithLp.toLp 2
          (CircleRealSobolev.reflect (CircleRealSobolev.shift (-ω) (DeltaPlus ω φ).fst),
           CircleRealSobolev.reflect (CircleRealSobolev.shift ω (DeltaPlus ω φ).snd)) := by
      have hrf : (-pairReflect (flipOp φ)).fst = -CircleRealSobolev.reflect φ.snd := rfl
      have hrs : (-pairReflect (flipOp φ)).snd = -CircleRealSobolev.reflect φ.fst := rfl
      have hfst : (DeltaPlus ω (-pairReflect (flipOp φ))).fst =
          CircleRealSobolev.reflect (CircleRealSobolev.shift (-ω) (DeltaPlus ω φ).fst) := by
        rw [DeltaPlus_fst, hrf, hrs, DeltaPlus_fst, map_neg,
          CircleRealSobolev.shift_reflect, map_add, map_neg, ← CircleRealSobolev.shift_add,
          neg_add_cancel, CircleRealSobolev.shift_zero, neg_neg, map_add, map_neg]
        abel
      have hsnd : (DeltaPlus ω (-pairReflect (flipOp φ))).snd =
          CircleRealSobolev.reflect (CircleRealSobolev.shift ω (DeltaPlus ω φ).snd) := by
        rw [DeltaPlus_snd, hrf, hrs, DeltaPlus_snd, map_neg,
          CircleRealSobolev.shift_reflect, neg_neg, map_sub, map_sub,
          ← CircleRealSobolev.shift_add, add_neg_cancel, CircleRealSobolev.shift_zero,
          sub_neg_eq_add]
        abel
      exact WithLp.ofLp_injective 2 (Prod.ext hfst hsnd)
    have hpot : inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2)
          (potentialMap (by norm_num : (1 / 2 : ℝ) < 2) V₁ V₂
            (DeltaPlus ω (-pairReflect (flipOp φ))))) oneb =
        inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2)
          (potentialMap (by norm_num : (1 / 2 : ℝ) < 2) V₁ V₂ (DeltaPlus ω φ))) oneb := by
      rw [hdp]
      have h1 : CircleRealSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
            (CircleRealSobolev.nemytskii (by norm_num : (1 / 2 : ℝ) < 2) V₁
              (CircleRealSobolev.reflect (CircleRealSobolev.shift (-ω) (DeltaPlus ω φ).fst))) =
          CircleRealSobolev.reflect (CircleRealSobolev.shift (-ω)
            (CircleRealSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
              (CircleRealSobolev.nemytskii (by norm_num : (1 / 2 : ℝ) < 2) V₁
                (DeltaPlus ω φ).fst))) := by
        rw [← CircleRealSobolev.reflect_nemytskii, ← CircleRealSobolev.shift_nemytskii,
          CircleRealSobolev.inclusion_reflect, CircleRealSobolev.inclusion_shift]
      have h2 : CircleRealSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
            (CircleRealSobolev.nemytskii (by norm_num : (1 / 2 : ℝ) < 2) V₂
              (CircleRealSobolev.reflect (CircleRealSobolev.shift ω (DeltaPlus ω φ).snd))) =
          CircleRealSobolev.reflect (CircleRealSobolev.shift ω
            (CircleRealSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
              (CircleRealSobolev.nemytskii (by norm_num : (1 / 2 : ℝ) < 2) V₂
                (DeltaPlus ω φ).snd))) := by
        rw [← CircleRealSobolev.reflect_nemytskii, ← CircleRealSobolev.shift_nemytskii,
          CircleRealSobolev.inclusion_reflect, CircleRealSobolev.inclusion_shift]
      rw [pairInclusion_apply, pairInclusion_apply, WithLp.prod_inner_apply,
        WithLp.prod_inner_apply]
      change inner ℝ (CircleRealSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
          (potentialMap (by norm_num : (1 / 2 : ℝ) < 2) V₁ V₂ _).fst) (oneb (s := 0)).fst +
        inner ℝ (CircleRealSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
          (potentialMap (by norm_num : (1 / 2 : ℝ) < 2) V₁ V₂ _).snd) (oneb (s := 0)).snd = _
      rw [potentialMap_fst, potentialMap_snd, potentialMap_fst, potentialMap_snd,
        oneb_def, pairConstMode_fst, pairConstMode_snd]
      change inner ℝ (CircleRealSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
          (CircleRealSobolev.nemytskii _ V₁
            (CircleRealSobolev.reflect (CircleRealSobolev.shift (-ω) (DeltaPlus ω φ).fst))))
          (CircleRealSobolev.constMode 1) +
        inner ℝ (CircleRealSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
          (CircleRealSobolev.nemytskii _ V₂
            (CircleRealSobolev.reflect (CircleRealSobolev.shift ω (DeltaPlus ω φ).snd))))
          (CircleRealSobolev.constMode 1) = _
      rw [h1, h2]
      calc inner ℝ (CircleRealSobolev.reflect (CircleRealSobolev.shift (-ω) _))
              (CircleRealSobolev.constMode 1) +
            inner ℝ (CircleRealSobolev.reflect (CircleRealSobolev.shift ω _))
              (CircleRealSobolev.constMode 1)
          = inner ℝ (CircleRealSobolev.shift (-ω) _) (CircleRealSobolev.reflect
              (CircleRealSobolev.constMode 1)) +
            inner ℝ (CircleRealSobolev.shift ω _) (CircleRealSobolev.reflect
              (CircleRealSobolev.constMode 1)) := by
              rw [CircleRealSobolev.inner_reflect_left, CircleRealSobolev.inner_reflect_left]
        _ = inner ℝ _ (CircleRealSobolev.constMode 1) +
            inner ℝ _ (CircleRealSobolev.constMode 1) := by
              simp [CircleRealSobolev.reflect_constMode, CircleRealSobolev.inner_shift,
                CircleRealSobolev.shift_constMode]
    simp only [neg_apply, ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.coe_toContinuousLinearMap]
      at hkin hpot ⊢
    rw [hkin, hpot]
  involution φ := by simp
  selfAdjoint φ η := by
    simp only [neg_apply, ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.coe_toContinuousLinearMap,
      inner_neg_left, inner_neg_right]
    refine congrArg Neg.neg ?_
    calc inner ℝ (pairReflect (flipOp φ)) η
        = inner ℝ (flipOp φ) (pairReflect η) := inner_pairReflect_left _ _
      _ = inner ℝ (flipOp φ) (flipOp (flipOp (pairReflect η))) := by rw [flipOp_flipOp]
      _ = inner ℝ φ (flipOp (pairReflect η)) := flipOp.inner_map_map _ _
      _ = inner ℝ φ (pairReflect (flipOp η)) := by rw [pairReflect_flipOp]
  anticomm_deriv φ := by
    simp only [neg_apply, ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.coe_toContinuousLinearMap,
      map_neg, ← pairDeriv_flipOp]
    rw [lem_R.1 (flipOp φ), neg_neg]

@[simp]
theorem springDimerSym_op2_apply (V₁ V₂ : ℝ → ℝ) (φ : SobolevPair 2) :
    (springDimerSym V₁ V₂).op2 φ = -pairReflect (flipOp φ) := by rfl

@[simp]
theorem springDimerSym_op0_apply (V₁ V₂ : ℝ → ℝ) (φ : SobolevPair 0) :
    (springDimerSym V₁ V₂).op0 φ = -pairReflect (flipOp φ) := by rfl

/-- Shift interaction of the spring-dimer symmetry (`lem: sd` conclusion):
`S_K (S^θ φ) = S^{-θ} (S_K φ)`. -/
theorem springDimerSym_pairShift (V₁ V₂ : ℝ → ℝ) (θ : ℝ) (φ : SobolevPair 2) :
    (springDimerSym V₁ V₂).op2 (pairShift θ φ) =
      pairShift (-θ) ((springDimerSym V₁ V₂).op2 φ) := by
  rw [springDimerSym_op2_apply, springDimerSym_op2_apply, ← pairShift_flipOp, lem_R.2.1, map_neg]

private theorem springDimerSym_nub1_eq_smul_iff (V₁ V₂ : ℝ → ℝ) {κ c σ : ℝ} (hκ : 1 < κ)
    (hc : speedOfSound κ (1 / 1) < |c|) (hσ : σ = 1 ∨ σ = -1) :
    (springDimerSym V₁ V₂).op2 (nub1 (s := 2) κ 1 c) = σ • nub1 (s := 2) κ 1 c ↔
      ∃ j : ℤ, (-1 : ℝ) ^ j = σ ∧ criticalFreq κ 1 c = (j : ℝ) * π := by
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ
  have hκ_ne : (1 - κ : ℝ) ≠ 0 := by linarith
  have hhet : 1 < 1 / (1 : ℝ) ∨ 1 < κ := Or.inr hκ
  set ω := criticalFreq κ 1 c
  set N := Nu_c κ c ω
  have hN_pos : 0 < N := Nu_c_pos hκ_pos one_pos hhet hc
  have hN_c : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hN_pos.ne'
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hcoord : (springDimerSym V₁ V₂).op2 (nub1 (s := 2) κ 1 c) = σ • nub1 (s := 2) κ 1 c ↔
      -(muVec κ c ω 1 : ℂ) = (σ : ℂ) * muVec κ c ω 0 := by
    constructor
    · intro heq
      have h1 := congrArg (fun u ↦ coeffPair u 1 0) heq
      simp only [springDimerSym_op2_apply, coeffPair_neg_apply, coeffPair_pairReflect,
        coeffPair_flipOp_zero, coeffPair_smul, PiLp.neg_apply, PiLp.smul_apply,
        Complex.real_smul, nub1_def, coeffPair_pairRealMode_neg one_ne_zero,
        coeffPair_pairRealMode_self one_ne_zero, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, star_div₀, Complex.star_def, Complex.conj_ofReal, muVec_one] at h1
      have h1' : -((1 + κ - c ^ 2 * ω ^ 2 : ℝ) / (N : ℂ)) = (σ : ℂ) * (muVec κ c ω 0 / (N : ℂ)) :=
        h1
      rw [← muVec_one] at h1'
      field_simp [hN_c] at h1' ⊢
      exact h1'
    · intro h0_eq
      have h1_eq : -(star (muVec κ c ω 0)) = (σ : ℂ) * muVec κ c ω 1 := by
        have hc' := congrArg (starRingEnd ℂ) h0_eq
        rw [map_neg, muVec_one, Complex.conj_ofReal, map_mul, Complex.conj_ofReal] at hc'
        have hm := congrArg (fun z : ℂ ↦ -(σ : ℂ) * z) hc'
        have hs : (σ : ℂ) * (σ : ℂ) = 1 := by exact_mod_cast (by nlinarith [hσ_sq] : σ * σ = 1)
        calc -(star (muVec κ c ω 0))
            = -((σ : ℂ) * ((σ : ℂ) * starRingEnd ℂ (muVec κ c ω 0))) := by
                rw [← mul_assoc, hs, one_mul]; rfl
          _ = -(σ : ℂ) * ((σ : ℂ) * starRingEnd ℂ (muVec κ c ω 0)) := by ring
          _ = -(σ : ℂ) * -(muVec κ c ω 1 : ℂ) := hm.symm
          _ = (σ : ℂ) * muVec κ c ω 1 := by rw [muVec_one]; ring
      have h_at_1 : ∀ i : Fin 2,
          coeffPair ((springDimerSym V₁ V₂).op2 (nub1 (s := 2) κ 1 c)) 1 i =
            coeffPair (σ • nub1 (s := 2) κ 1 c) 1 i := fun i ↦ by
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, springDimerSym_op2_apply, coeffPair_neg_apply,
            coeffPair_pairReflect, coeffPair_flipOp_zero, coeffPair_smul, PiLp.neg_apply,
            PiLp.smul_apply, Complex.real_smul, nub1_def,
            coeffPair_pairRealMode_neg one_ne_zero, coeffPair_pairRealMode_self one_ne_zero,
            PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_div₀,
            Complex.star_def, Complex.conj_ofReal, muVec_one]
          rw [← neg_div]
          rw [muVec_one] at h0_eq
          rw [h0_eq, mul_div_assoc]
        · simp only [Fin.mk_one, Fin.isValue, springDimerSym_op2_apply, coeffPair_neg_apply,
            coeffPair_pairReflect, coeffPair_flipOp_one, coeffPair_smul, PiLp.neg_apply,
            PiLp.smul_apply, Complex.real_smul, nub1_def,
            coeffPair_pairRealMode_neg one_ne_zero, coeffPair_pairRealMode_self one_ne_zero,
            PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_div₀,
            Complex.star_def, Complex.conj_ofReal]
          change -(star (muVec κ c ω 0) / (N : ℂ)) = (σ : ℂ) * (muVec κ c ω 1 / (N : ℂ))
          rw [← neg_div, h1_eq, mul_div_assoc]
      apply ext_coeffPair; intro n
      rcases eq_or_ne n 1 with rfl | hn1
      · exact WithLp.ofLp_injective 2 (funext h_at_1)
      · rcases eq_or_ne n (-1) with rfl | hnm1
        · ext i; rw [coeffPair_neg_coord, coeffPair_neg_coord, h_at_1 i]
        · have hn1' : -n ≠ 1 := by omega
          have hnm1' : -n ≠ -1 := by omega
          ext i
          simp only [springDimerSym_op2_apply, coeffPair_neg_apply, coeffPair_pairReflect,
            coeffPair_smul, PiLp.neg_apply, PiLp.smul_apply, Complex.real_smul]
          fin_cases i
          · change -(coeffPair (nub1 (s := 2) κ 1 c) (-n) 1) =
                (σ : ℂ) * coeffPair (nub1 (s := 2) κ 1 c) n 0
            rw [nub1_def, coeffPair_pairRealMode_of_ne hn1' hnm1',
              coeffPair_pairRealMode_of_ne hn1 hnm1]; simp
          · change -(coeffPair (nub1 (s := 2) κ 1 c) (-n) 0) =
                (σ : ℂ) * coeffPair (nub1 (s := 2) κ 1 c) n 1
            rw [nub1_def, coeffPair_pairRealMode_of_ne hn1' hnm1',
              coeffPair_pairRealMode_of_ne hn1 hnm1]; simp
  rw [hcoord]
  have hexp : muVec κ c ω 0 = ((1 + κ) * Real.cos ω : ℝ) + ((1 - κ) * Real.sin ω : ℝ) * I := by
    rw [muVec_zero, mul_comm I (ω : ℂ),
      show -I * (ω : ℂ) = ((-ω : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  have hc_eval : ∀ (j : ℤ), ω = (j : ℝ) * π → 1 + κ - c ^ 2 * ω ^ 2 = -(1 + κ) := by
    intro j hj
    have heq := one_add_sub_c_sq_mul_criticalFreq_sq_eq hκ_pos one_pos hhet hc
    have hcos : Real.cos ω ^ 2 = 1 := by
      rw [hj, Real.cos_int_mul_pi, sq, ← mul_zpow]; norm_num
    have hrho : rhoTilde κ (1 / 1) ω = 2 * (1 + κ) := by
      rw [rhoTilde_def, div_one, hcos]
      have hid : (1 + (1 : ℝ)) ^ 2 * (1 - κ) ^ 2 + 4 * κ * ((1 - 1) ^ 2 + 4 * 1 * 1) =
          (2 * (1 + κ)) ^ 2 := by ring
      rw [hid, Real.sqrt_sq (by positivity)]
    change 1 + κ - c ^ 2 * ω ^ 2 = _
    rw [heq]
    change -(((1 + κ) * (1 / 1 - 1) + rhoTilde κ (1 / 1) ω) / 2) = -(1 + κ)
    rw [hrho]; ring
  rw [Complex.ext_iff, muVec_one, hexp]
  simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero,
    Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, mul_one, zero_add]
  constructor
  · rintro ⟨hre, him⟩
    have hsin : Real.sin ω = 0 := by
      have hmul : σ * ((1 - κ) * Real.sin ω) = 0 := by linarith
      exact (mul_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left hσ_ne)).resolve_left hκ_ne
    obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.1 hsin
    refine ⟨j, ?_, hj.symm⟩
    have hc_j := hc_eval j hj.symm
    rw [hc_j, hj.symm, Real.cos_int_mul_pi] at hre
    have h1k : 1 + κ ≠ 0 := by linarith
    have hprod : 1 = σ * (-1 : ℝ) ^ j := by nlinarith
    calc (-1 : ℝ) ^ j = σ * σ * (-1 : ℝ) ^ j := by rw [← sq, hσ_sq, one_mul]
      _ = σ * (σ * (-1 : ℝ) ^ j) := by ring
      _ = σ := by rw [← hprod, mul_one]
  · rintro ⟨j, hσj, hω⟩
    refine ⟨?_, ?_⟩
    · rw [hc_eval j hω, hω, Real.cos_int_mul_pi, hσj]
      nlinarith [hσ_sq]
    · rw [hω, Real.sin_int_mul_pi]; ring

/-- Spring-dimer kernel symmetry characterization (`lem: sd nub sym`, App. B.6):
for `m = 1`, `κ > 1`, and `|c| > c_⋆`, `S_K ν₁^c = ν₁^c` iff `ω_c = j π` with `j` even,
and `S_K ν₁^c = -ν₁^c` iff `ω_c = j π` with `j` odd. -/
theorem lem_sd_nub_sym (V₁ V₂ : ℝ → ℝ) {κ c : ℝ} (hκ : 1 < κ)
    (hc : speedOfSound κ (1 / 1) < |c|) :
    ((springDimerSym V₁ V₂).op2 (nub1 (s := 2) κ 1 c) = nub1 (s := 2) κ 1 c ↔
      ∃ j : ℤ, Even j ∧ criticalFreq κ 1 c = (j : ℝ) * π) ∧
    ((springDimerSym V₁ V₂).op2 (nub1 (s := 2) κ 1 c) = -(nub1 (s := 2) κ 1 c) ↔
      ∃ j : ℤ, Odd j ∧ criticalFreq κ 1 c = (j : ℝ) * π) := by
  have h1 := springDimerSym_nub1_eq_smul_iff V₁ V₂ hκ hc (Or.inl rfl)
  have h2 := springDimerSym_nub1_eq_smul_iff V₁ V₂ hκ hc (Or.inr rfl)
  simp only [one_smul, neg_one_smul] at h1 h2
  constructor
  · rw [h1]; constructor <;> rintro ⟨j, hj, hw⟩
    · refine ⟨j, ?_, hw⟩
      rcases Int.even_or_odd j with hev | hod
      · exact hev
      · exfalso; rw [hod.neg_one_zpow] at hj; norm_num at hj
    · exact ⟨j, hj.neg_one_zpow, hw⟩
  · rw [h2]; constructor <;> rintro ⟨j, hj, hw⟩
    · refine ⟨j, ?_, hw⟩
      rcases Int.even_or_odd j with hev | hod
      · exfalso; rw [hev.neg_one_zpow] at hj; norm_num at hj
      · exact hod
    · exact ⟨j, hj.neg_one_zpow, hw⟩

end ConcreteSymmetries

end Papers.arxiv_2412_17733
